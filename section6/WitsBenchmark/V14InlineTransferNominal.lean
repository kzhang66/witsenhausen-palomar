/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferCutSpeed_M
public import WitsBenchmark.V14InlineTransferRayMass
public import WitsBenchmark.V14InlineTransferRadii

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit Central Reference

theorem nominal_distance {θ : ℝ} (h : |θ-phase| ≤ 3.45e-8) (i : Fin 6) (b : Bool) :
    |pinnedCut i b θ-signedCut i b| ≤ 5.1e-8 := by
  let J := Icc (phase-0.003) (phase+0.003)
  have hd (x) (hx : x ∈ J) : ‖deriv (pinnedCut i b) x‖ ≤ 1.34 := by
    rw [Real.norm_eq_abs]
    exact (cut_speed (θ:=x) (abs_le.mpr
      ⟨by unfold J phase at hx;linarith only [hx.1],
       by unfold J phase at hx;linarith only [hx.2]⟩) (cutIndex i b)).le
  have h₀ : phase ∈ J := ⟨by linarith,by linarith⟩
  have hθ : θ ∈ J := ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩
  have hw := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => pin_differentiable i b x) hd (convex_Icc _ _) h₀ hθ
  simp only [Real.norm_eq_abs] at hw
  have he : (deltaN i:ℝ)/10^15 ≤ 3e-9 := by fin_cases i <;> norm_num [deltaN]
  linarith only [abs_sub_le (pinnedCut i b θ) (pinnedCut i b phase) (signedCut i b),
    hw,he,h,anchor_gap i b]

theorem nominal_abs {θ : ℝ} (h : |θ-phase| ≤ 3.45e-8) (i : Fin 6) (b : Bool) :
    |pinnedCut i b θ| ≤ anchorCut i+5.1e-8 := by
  linarith only [abs_sub_abs_le_abs_sub (pinnedCut i b θ) (signedCut i b),
    signed_abs i b, nominal_distance h i b]

theorem cut4 : cutNat 4 = 31972096890738547893227906874440850 := by decide +kernel
theorem cut5 : cutNat 5 = 40371663110923566403157801297064190 := by decide +kernel

theorem nominal_floors {θ : ℝ} (h : |θ-phase| ≤ 3.45e-8) (b : Bool) :
    1.05e-10 < dens classical (pinnedCut 4 b θ) ∧
    5.55e-16 ≤ dens classical (pinnedCut 5 b θ) := by
  constructor
  · refine lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) state_floors.1) (strip_radial ?_)
    apply le_trans (nominal_abs h 4 b)
    rw [cut_eq]
    norm_num [cut4,cut5,abs_div]
  refine le_trans state_floors.2.2 (strip_radial ?_)
  apply le_trans (nominal_abs h 5 b)
  rw [cut_eq]
  norm_num [cut4,cut5,abs_div]

theorem start_intervals {θ x y : ℝ} (h : |θ-phase| ≤ 3.45e-8) (b : Bool)
    (hx : |x-pinnedCut 4 b θ| ≤ Fine.rad 0/sqrt 1.05e-10)
    (hy : |y-pinnedCut 5 b θ| ≤ Fine.rad 0/sqrt 5.55e-16) :
    |x| ∈ Icc (31.9720:ℝ) 31.9722 ∧ |y| ∈ Icc (40.3696:ℝ) 40.3738 := by
  have hd (i : Fin 6) (z : ℝ) :
      |(|z| - anchorCut i)| ≤ |z-pinnedCut i b θ|+5.1e-8 := by
    rw [←signed_abs i b]
    exact (abs_abs_sub_abs_le _ _).trans
      ((abs_sub_le z (pinnedCut i b θ) (signedCut i b)).trans
        (add_le_add le_rfl (nominal_distance h i b)))
  have h₁ := hd 4 x
  have h₂ := hd 5 y
  rw [cut_eq,abs_le] at h₁ h₂
  norm_num [cut4,cut5,abs_div] at h₁ h₂
  exact ⟨⟨by linarith only [h₁.1,hx,start_bounds.1],by linarith only [h₁.2,hx,start_bounds.1]⟩,
    ⟨by linarith only [h₂.1,hy,start_bounds.2],by linarith only [h₂.2,hy,start_bounds.2]⟩⟩

end Wits.Gaussian.V14.InlineTransfer
