/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseEstimate_M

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

variable {θ y u A L : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

theorem gauss_pos (x : ℝ) : 0 < gauss x := mul_pos norm_pos (Real.exp_pos _)

theorem gaussian_far (ha : 29 < |y-A|) (hu : |u-A| ≤ 0.20) :
    gauss (y-u) ≤ gauss 28.8 := by
  have hh : 28.8 ≤ |y-u| := by linarith only [ha,hu,abs_sub_le y u A]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 28.8) hh 2
  rw [sq_abs] at he
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) norm_pos.le

theorem gaussian_far_size : gauss 28.8 < Real.exp (-182)/10^100 := by
  have hh : (10:ℝ)^100 < Real.exp 232 := by
    have hg : (2.718:ℝ)^232 ≤ Real.exp 232 := by simpa using exp_lower_nat 232
    exact lt_of_lt_of_le (by norm_num) hg
  rw [gauss,lt_div_iff₀ (by norm_num : 0 < (10:ℝ)^100),mul_assoc]
  refine (mul_le_of_le_one_left (by positivity)
    (show unitFactor ≤ 1 by linarith only [normal_hull.2])).trans_lt ?_
  refine (mul_lt_mul_of_pos_left hh (Real.exp_pos _)).trans_le ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  norm_num

theorem density_cap (x : ℝ) : sourcePdf x ≤ 0.08 := by
  have he : sourceShape x ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact (mul_le_of_le_one_right (div_nonneg norm_pos.le (by norm_num)) he).trans
    (by linarith only [normal_hull.2])

theorem moved_node_weight_sum (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) :
    (∑ j, moveM θ v (i,j)) ≤ 1 := by
  have hu := mapped_span ht hv i
  have h₁ (j) : moveM θ v (i,j) ≤ |ruleCoeff j| *0.4 := by
    rw [move_identity,mul_assoc]
    have hj := (nodes_checked j).1
    have h₂ : 0 < ruleCoeff j := by linarith only [hj]
    rw [abs_of_pos h₂]
    refine mul_le_mul_of_nonneg_left ?_ h₂.le
    exact (mul_le_mul (show spanW (displaced θ v) i/2 ≤ 4.53 by linarith only [hu])
      (density_cap _) (sourcePdf_pos _).le (by norm_num)).trans (by norm_num)
  refine (Finset.sum_le_sum (fun j _ => h₁ j)).trans ?_
  rw [←Finset.sum_mul]
  linarith only [weights_norm]

theorem far_piece (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (ha : 29 < |y-phaseCenter θ i|) {g : ℝ → ℝ}
    (hg : ∀ u, |u| ≤ 45 → |g u| ≤ L) (hL : 0 < L) :
    |meshFiltered θ v i y g| < 2*gauss 28.8*L ∧
    |filtered θ v i y g| < 2*gauss 28.8*L := by
  have hb : 0 < gauss 28.8*L := mul_pos (gauss_pos _) hL
  constructor
  · refine lt_of_le_of_lt ?_ (show gauss 28.8*L < 2*gauss 28.8*L by linarith only [hb])
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_of_le_one_left hb.le (moved_node_weight_sum ht hv i))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h₁ := (original_geometry ht (still_inside ht hv i j)).2.2.2.1
    have h₂ : |moveU θ v (i,j)-phaseCenter θ i| ≤ 0.20 := by
      change |realSignal θ i (moveX θ v i j)+lifted v i-phaseCenter θ i| ≤ 0.20
      rw [add_sub_right_comm]
      exact (abs_add_le _ _).trans (by linarith only [h₁,lift_size hv i])
    have h₃ := (moved_strip ht hv).positive (i,j)
    rw [abs_mul,abs_mul,abs_of_pos h₃,abs_of_pos (gauss_pos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (gaussian_far ha h₂)
      (hg _ (moved_limits ht hv i j).2.1) (abs_nonneg _) (gauss_pos _).le) h₃.le
  have hu := mapped_span ht hv i
  unfold spanW at hu
  have h₁ := proper_interval ht hv i
  unfold filtered sourceIntegral
  rw [←Real.norm_eq_abs]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=0.08*(gauss 28.8*L)) ?_) ?_
  swap
  · rw [abs_of_pos (sub_pos.mpr h₁)]
    linarith only [mul_lt_mul_of_pos_right hu hb,hb]
  intro x hx
  have hx' := uIoc_subset_uIcc hx
  rw [uIcc_of_le h₁.le] at hx'
  have hh := (raised_band ht hv hx').2
  have ha' := (displaced_geometry ht hv hx').2.1
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (sourcePdf_pos _),abs_of_pos (gauss_pos _)]
  exact mul_le_mul (density_cap x)
    (mul_le_mul (gaussian_far ha hh.le) (hg _ (ha'.le.trans (by norm_num)))
      (abs_nonneg _) (gauss_pos _).le)
    (mul_nonneg (gauss_pos _).le (abs_nonneg _)) (by norm_num)

end Ellipse

end Wits.Gaussian.V14.Phase
