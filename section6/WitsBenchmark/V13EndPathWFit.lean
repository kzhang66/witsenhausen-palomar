/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWResponse
public import Mathlib.MeasureTheory.Order.Group.Lattice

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


theorem series_cont (θ : ℝ) (i : Fin 13) : Continuous (cellSeries θ i) :=
  continuous_iff_continuousAt.mpr (fun z => (slope_derivative θ i z).continuousAt)

theorem mass_cont (θ y : ℝ) (i : Fin 13) : Continuous (rowMass θ y i) := by
  have hh := series_cont θ i
  unfold rowMass gauss sourceW sourceShape pointW
  fun_prop

theorem row_positive (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) (i : Fin 13) (t : ℝ) :
    0 < rowMass θ y i t := by
  have hp : 0 < spanW (phaseCut θ) i := width_pos ht i
  have hc := norm_pos
  unfold rowMass gauss sourceW sourceShape
  positivity

theorem density_positive (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) :
    0 < density0 θ y := by
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  exact intervalIntegral.integral_pos (by norm_num) (mass_cont θ y i).continuousOn
    (fun x _ => (row_positive ht y i x).le) ⟨0,by norm_num,row_positive ht y i 0⟩

theorem series_range (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (hx : |x| ≤ 1) :
    |cellSeries θ i x| ≤ 45 := by
  rw [←from_cell ht]
  exact (original_geometry ht (phase_point ht i hx)).2.1.1.le.trans (by norm_num)

theorem fitted_range (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) : |fitted0 θ y| ≤ 45 := by
  rw [fitted0,abs_div,abs_of_pos (density_positive ht y),div_le_iff₀ (density_positive ht y),
    moment0,density0,Finset.mul_sum]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => referenceW (fun t => rowMass θ y i t*cellSeries θ i t))) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hc := mass_cont θ y i
  unfold referenceW
  rw [←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
    (intervalIntegral.integral_mono_on (by norm_num)
      ((hc.mul (series_cont θ i)).abs.intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _) ?_)
  intro t ht'
  rw [abs_mul,abs_of_pos (row_positive ht y i t),mul_comm]
  exact mul_le_mul_of_nonneg_right (series_range ht i (abs_le.mpr ht')) (row_positive ht y i t).le

theorem moment_vanish (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) :
    ∑ i, referenceW (momentDiff θ y (fitted0 θ y) i) = 0 := by
  have hp := (density_positive ht y).ne'
  have he : moment0 θ y-density0 θ y*fitted0 θ y = 0 := by
    rw [fitted0,mul_div_cancel₀ _ hp,sub_self]
  rw [←he,moment0,density0,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold referenceW momentDiff
  have hc := mass_cont θ y i
  rw [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_sub
    ((hc.fun_mul (series_cont θ i)).intervalIntegrable _ _)
    ((hc.fun_mul continuous_const).intervalIntegrable _ _)]
  simp only [mul_sub]

end Wits.Gaussian.V13.FixedPath
