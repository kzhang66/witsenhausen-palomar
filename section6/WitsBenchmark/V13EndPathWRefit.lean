/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWFit
public import WitsBenchmark.V13EndPathWBoundary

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


theorem sum_convert (ht : |θ-pinned| ≤ 0.000000035) (y b : ℝ) :
    ∑ i, discreteW (momentDiff θ y b i) = gridDensity θ y*(gridFit θ y-b) := by
  rw [mul_sub,gridFit,mul_div_cancel₀ _ (grid_pos ht y).ne',gridDensity,Finset.sum_mul,
    ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [momentDiff,rowMass,singleDensity,nodeWeight,nodeSignal,nodePoint,from_cell ht]
  unfold sourceW sourcePdf spanW phaseLength
  ring

theorem refit_bound_tight (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) :
    gridDensity θ y * |gridFit θ y-fitted0 θ y| < 5.5/10^47 := by
  have hh := all_cells (difference_disk ht (fitted_range ht y) y) (by norm_num)
  rw [←abs_of_pos (grid_pos ht y),←abs_mul,←sum_convert ht,
    ←sub_zero (∑ i, discreteW (momentDiff θ y (fitted0 θ y) i)),
    ←moment_vanish ht y,←Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ?_ ((hh.1.trans_lt hh.2).trans (by norm_num))
  simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i =>
    discreteW (momentDiff θ y (fitted0 θ y) i)-referenceW (momentDiff θ y (fitted0 θ y) i))

theorem refit_bound (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) :
    gridDensity θ y * |gridFit θ y-fitted0 θ y| < 6/10^47 :=
  (refit_bound_tight ht y).trans (by norm_num)

theorem refit_cut (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) (hy : |y| ≤ 60) :
    sourcePdf x*gauss (y-realSignal θ i x)*|gridFit θ y-fitted0 θ y| < 200*(5.5/10^47) := by
  refine (mul_le_mul_of_nonneg_right (boundary_ratio ht i he hy) (abs_nonneg _)).trans_lt ?_
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left (refit_bound_tight ht y) (by norm_num)

theorem refit_force (ht : |θ-pinned| ≤ 0.000000035) (hy : |y| ≤ 60) :
    ∑ i, ∑ j, singleDensity θ y i j*
      |forceFactor (nodeSignal θ i j) y (gridFit θ y)-
        forceFactor (nodeSignal θ i j) y (fitted0 θ y)| < 10^4*(6/10^47) := by
  have hr : gridDensity θ y*(10^4*|gridFit θ y-fitted0 θ y|) < 10^4*(6/10^47) := by
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left (refit_bound ht y) (by norm_num)
  refine lt_of_le_of_lt ?_ hr
  rw [gridDensity,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (factor_lipschitz (grid_amplitude ht i j).le
    hy (grid_fit_range ht y) (fitted_range ht y)).1 (single_pos ht y i j).le

end Wits.Gaussian.V13.FixedPath
