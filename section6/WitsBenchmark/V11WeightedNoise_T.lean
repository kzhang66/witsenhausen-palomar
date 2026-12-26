/- Part of the Lean 4.36 version of the v14 development. -/
module
public import Wits.V11SwapAverage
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
def outside (r : ℝ) := {z : ℝ | r < |z|}
def high (r : ℝ) := (outside r).indicator (fun z => z^4)

theorem high_meas (r : ℝ) : Measurable (high r) :=
  (measurable_id.pow_const 4).indicator (measurableSet_lt measurable_const measurable_id.abs)

theorem high_nn (r z : ℝ) : 0 ≤ high r z :=
  indicator_nonneg (fun x _ => by positivity) _

theorem high_int (r : ℝ) : Integrable (high r) noise :=
  (Transfer.noise_int 4).indicator (measurableSet_lt measurable_const measurable_id.abs)

theorem high_split (r z : ℝ) : (z^2)^2 ≤ r^4 + high r z := by
  by_cases hz : r < |z|
  · rw [high,indicator_of_mem (show z ∈ outside r from hz)]
    linarith [show 0 ≤ r^4 by positivity]
  have he := pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp hz) 4
  rw [Even.pow_abs (by decide : Even 4)] at he
  linarith [high_nn r z]

end Swap

end Wits.Gaussian.V11
