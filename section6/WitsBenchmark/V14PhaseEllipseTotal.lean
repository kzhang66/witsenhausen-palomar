/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseFar

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y L : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def conditions (θ : ℝ) (v : Fin 14 → ℝ) (g : ℝ → ℝ) (L : ℝ) :=
  (∀ u, |u| ≤ 45 → |g u| ≤ L) ∧
  ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ x : ℝ, G x = (g x:ℂ)) ∧
    ∀ i t, ‖G (signal θ v i (jouk (circle6 t)))‖ ≤ L

theorem per_cell (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    {g : ℝ → ℝ} (hg : conditions θ v g L) (hL : 0 < L) (i : Fin 13) (y : ℝ) :
    |meshFiltered θ v i y g - filtered θ v i y g| ≤
      (2/10^35)*L*sourceDensity θ v i y + 4*gauss 28.8*L := by
  obtain ⟨hr,G,hG,he,hb⟩ := hg
  rcases le_or_gt |y-phaseCenter θ i| 29 with ha|ha
  · exact (close_error ht hv ha hG he hL (hb i)).le.trans
      (le_add_of_nonneg_right (by have := gauss_pos 28.8;positivity))
  obtain ⟨h₁,h₂⟩ := far_piece ht hv ha hr hL
  refine (abs_sub _ _).trans ?_
  have hp := density_nonneg ht hv y i
  exact (show _ ≤ 4*gauss 28.8*L by linarith only [h₁,h₂]).trans
    (le_add_of_nonneg_left (by positivity))

theorem filtered_bound (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) {g : ℝ → ℝ} (hg : conditions θ v g L) (hL : 0 < L) :
    |(∑ i, meshFiltered θ v i y g) - ∑ i, filtered θ v i y g| <
      (1/10^34)*L*density θ v y := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  refine (Finset.sum_le_sum (fun i _ => per_cell ht hv hg hL i y)).trans_lt ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←density]
  have htiny := gaussian_far_size.trans (div_lt_div_of_pos_right
    (continuous_floor ht hv hy) (by norm_num))
  have hp := (Real.exp_pos _).trans (continuous_floor ht hv hy)
  linarith only [mul_lt_mul_of_pos_right htiny hL,mul_pos hL hp]

theorem mass_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) :
    |rDensity (moveM θ v) (moveU θ v) y-density θ v y| < density θ v y / 10^34 := by
  have hc : conditions θ v (fun _ => 1) 1 :=
    ⟨fun _ _ => by norm_num,fun _ => 1,differentiable_const _,fun _ => by simp,
      fun _ _ => by simp⟩
  have he := filtered_bound ht hv hy hc (by norm_num)
  simpa only [meshFiltered,filtered,mul_one,rDensity,rWeight,Fintype.sum_prod_type,
    density,sourceDensity,one_mul,div_eq_mul_inv,mul_comm (_⁻¹:ℝ)] using he

theorem signal_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (t : ℝ) :
    ‖signal θ v i (jouk (circle6 t))‖ ≤ 47 := by
  have hh := (mapped_geometry ht hv i t).2.1
  have ha := center_drift ht i
  rw [←center_zero] at ha
  have h₁ : |phaseCenter θ i| ≤ 45 := by
    linarith only [(abs_sub_abs_le_abs_sub (phaseCenter θ i) (phaseCenter pinned i)).trans ha,
      (amplitude_start i).1]
  have hd := norm_add_le (signal θ v i (jouk (circle6 t))-(phaseCenter θ i:ℂ)) (phaseCenter θ i:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hd
  linarith only [hd,hh,h₁]

theorem signal_conditions (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002) :
    conditions θ v id 47 :=
  ⟨fun _ h => h.trans (by norm_num),id,differentiable_id,fun _ => rfl,signal_size ht hv⟩

end Ellipse

end Wits.Gaussian.V14.Phase
