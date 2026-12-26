/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathAASource

@[expose] public section

/-! ### V13EndPathAACoverage -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem cross_nodes {n : ℕ} (f : Fin (n+2) → ℝ) (hl : f 0 ≤ x) (hr : x ≤ f (Fin.last (n+1))) :
    ∃ i : Fin (n+1), x ∈ Icc (f i.castSucc) (f i.succ) := by
  by_contra h
  have hh : ∀ i, f i ≤ x := by
    intro i
    induction i using Fin.induction with
    | zero => exact hl
    | succ i ih => exact le_of_not_ge fun hi => h ⟨i,ih,hi⟩
  apply h
  exact ⟨Fin.last n,hh _,by rw [Fin.succ_last];exact hr⟩

theorem grid_resolution (ht : |θ-pinned| ≤ 0.000000035)
    (hx : x ∈ phaseCell θ i) : ∃ j, |x-nodePoint θ i j| < 0.5 := by
  let f := nodePoint θ i
  have hp := width_pos ht i
  have hu := (lengths ht i).2
  have he (j : Fin 48) : f j-phaseCut θ i.castSucc =
      phaseLength θ i/2*(ruleNode j+1) := (point_identity _ _ _).1
  have hb (j : Fin 48) : phaseCut θ i.succ-f j =
      phaseLength θ i/2*(1-ruleNode j) := (point_identity _ _ _).2
  by_cases hl : x ≤ f 0
  · refine ⟨0,?_⟩
    change |x-f 0| < 0.5
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    have hn := extreme_nodes.1
    rw [sub_neg_eq_add] at hn
    have hh := mul_le_mul_of_nonneg_left hn.le hp.le
    linarith only [hh,hx.1,hu,he 0]
  by_cases hr : f 47 ≤ x
  · refine ⟨47,?_⟩
    change |x-f 47| < 0.5
    rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    have hh := mul_le_mul_of_nonneg_left extreme_nodes.2.le hp.le
    linarith only [hh,hx.2,hu,hb 47]
  obtain ⟨j,hj,hk⟩ := cross_nodes (n:=46) f (le_of_not_ge hl) (le_of_not_ge hr)
  refine ⟨j.castSucc,?_⟩
  change |x-f j.castSucc| < 0.5
  rw [abs_of_nonneg (sub_nonneg.mpr hj)]
  have hh := mul_le_mul_of_nonneg_left (rule_steps j).2.le hp.le
  linarith only [he j.castSucc,he j.succ,hk,hh,hu]

theorem central_grid (ht : |θ-pinned| ≤ 0.000000035)
    (hy : |y| ≤ 44) : ∃ i j, |y-nodePoint θ i j| < 0.5 ∧ |y-nodeSignal θ i j| < 5.06 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  obtain ⟨i,hi⟩ := cross_nodes (n:=12) (phaseCut θ)
    (show phaseCut θ 0 ≤ y by linarith only [hl,(anchored_switches θ).1])
    (show y ≤ phaseCut θ 13 by linarith only [hr,(anchored_switches θ).2.1])
  obtain ⟨j,hj⟩ := grid_resolution ht hi
  have hh : |nodeSignal θ i j-nodePoint θ i j| < 4.55 :=
    (original_geometry ht (phase_point ht i (nodes_checked j).2.le)).2.2.1
  refine ⟨i,j,hj,(abs_sub_le _ (nodePoint θ i j) _).trans_lt ?_⟩
  rw [abs_sub_comm (nodePoint θ i j)]
  linarith only [hh,hj]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathAAMass -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem node_positive (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    0 < nodeWeight θ i j :=
  mul_pos (lt_trans (by norm_num) (grid_weight ht i j)) (sourcePdf_pos _)

theorem phase_pdf_bound (x : ℝ) : sourcePdf x ≤ 0.08 := by
  rw [sourcePdf,sourceShape]
  exact (mul_le_of_le_one_right (div_nonneg norm_pos.le (by norm_num))
    (Real.exp_le_one_iff.mpr (by nlinarith))).trans (by linarith only [normal_hull.2])

theorem phase_cell_sum (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    ∑ j, nodeWeight θ i j ≤ 2.01*(9.04/2*0.08) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right weights_norm (by norm_num))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : 0 ≤ ruleCoeff j := (by norm_num : (0:ℝ) ≤ 0.002).trans (nodes_checked j).1.le
  rw [nodeWeight,mul_assoc,abs_of_nonneg hj]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (by linarith only [(lengths ht i).2]) (phase_pdf_bound _) (sourcePdf_pos _).le
    (by norm_num)) hj

theorem phase_total (ht : |θ-pinned| ≤ 0.000000035) :
    ∑ i, ∑ j, nodeWeight θ i j ≤ 9.5 := by
  refine (Finset.sum_le_sum fun i _ => phase_cell_sum ht i).trans ?_
  norm_num

theorem node_bounded (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    nodeWeight θ i j ≤ 1 := by
  refine (mul_le_mul (node_scale ht i j).2 (phase_pdf_bound _) (sourcePdf_pos _).le
    (by norm_num)).trans ?_
  norm_num

theorem phase_cell_tail (ht : |θ-pinned| ≤ 0.000000035)
    (f : Fin 13 → Fin 48 → ℝ) (hf : ∀ i j, f i j ≤ 1/10^115) :
    ∑ i, ∑ j, nodeWeight θ i j*f i j < 1/10^114 := by
  refine lt_of_le_of_lt ?_ ((mul_le_mul_of_nonneg_right (phase_total ht)
    (by norm_num : (0:ℝ)≤1/10^115)).trans_lt (by norm_num : (9.5:ℝ)*(1/10^115)<1/10^114))
  simp only [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hf i j) (node_positive ht i j).le

end Wits.Gaussian.V13.FixedPath
end
end
