/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V11WeightedNoise_T
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Swap
open Transfer Reference
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} {f g : Ω → ℝ → ℝ} {r s t u v w d : ℝ}
def psi (m n : Measure ℝ) (y : ℝ) := |post m y-post n y| * Real.sqrt (density m y)

theorem density_meas (m : Measure ℝ) [IsProbabilityMeasure m] : Measurable (density m) := by
  simpa only [Measure.map_id] using
    (show Measurable (density (m.map id)) by
      rw [funext (density_map m measurable_id)]
      exact mden m measurable_id)

theorem psi_meas (m n : Measure ℝ) [IsProbabilityMeasure m] [IsProbabilityMeasure n] :
    Measurable (psi m n) :=
  ((post_cont m).measurable.sub (post_cont n).measurable).abs.mul (density_meas _).sqrt



theorem scale_bound {F : ℝ → ℝ} (h : Bound volume F a) (c : ℝ) :
    Bound volume (fun y => c*F y) (c*a) := by
  refine ⟨measurable_const.mul h.meas,?_,?_⟩
  · simp only [mul_pow]
    exact h.int.const_mul _
  simp only [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.sq (sq_nonneg _)


end Swap

end Wits.Gaussian.V11
