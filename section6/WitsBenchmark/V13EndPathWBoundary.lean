/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWGaussian_M
public import WitsBenchmark.V13EndPathWDifference

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}


theorem boundary_ratio (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) (hy : |y| ≤ 60) :
    sourcePdf x * gauss (y-realSignal θ i x) ≤ 200*gridDensity θ y := by
  obtain ⟨hx,_⟩ := near_node ht i he
  obtain ⟨k,hk,hs,hm⟩ := cut_to_grid ht i he
  have hn : nodePoint θ i k ∈ phaseCell θ i := phase_point ht i (nodes_checked k).2.le
  have hu : |realSignal θ i x| ≤ 45 :=
    (original_geometry ht hx).2.1.1.le.trans (by norm_num)
  let a := nodeSignal θ i k
  let u := realSignal θ i x
  let c := nodePoint θ i k
  let d := (c^2-x^2)/50+((y-a)^2-(y-u)^2)/2
  have hd : d ≤ 0.1 :=
    factor_exponents (cell_radius ht hx).le (cell_radius ht hn).le hk hu
      (grid_amplitude ht i k).le hs.le hy rfl
  have hr : Real.exp d ≤ 200*(ruleCoeff k*(phaseLength θ i/2)) :=
    ((Real.exp_le_exp.mpr hd).trans (Real.exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num))).trans (by linarith)
  have hrel : sourcePdf x*gauss (y-u) =
      Real.exp d*(sourcePdf c*gauss (y-a)) := by
    unfold gauss sourcePdf sourceShape
    rw [show d = -(x^2/50)-((y-u)^2/2)- (-(c^2/50)-((y-a)^2/2)) by unfold d;ring,
      Real.exp_sub]
    simp only [sub_eq_add_neg,Real.exp_add]
    field_simp
  have hp := mul_nonneg (sourcePdf_pos c).le (show 0 ≤ gauss (y-a) from
    (mul_pos norm_pos (Real.exp_pos _)).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (retain_one ht y i k) (by norm_num : (0:ℝ)≤200))
  change sourcePdf x*gauss (y-u) ≤ 200*(ruleCoeff k*(phaseLength θ i/2)*sourcePdf c*gauss (y-a))
  rw [hrel]
  exact (mul_le_mul_of_nonneg_right hr hp).trans_eq (by ring)

end Wits.Gaussian.V13.FixedPath
