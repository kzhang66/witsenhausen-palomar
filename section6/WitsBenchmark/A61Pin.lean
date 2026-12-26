/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.A61Inputs
public import WitsBenchmark.CP86Measured_T

@[expose] public section

/-! The cost and the slope of the arc family at the phase itself, a premise of the price of E.18. The panels do not give it (the numbers are of
size 1e-16). They come from the exact rows CP81 (`actual_twelve`). -/
namespace Wits.Gaussian.V14.Split
open Set InnerPaper.Near.TrialGrid Outer.Debit
open Reference (benchmark)
theorem arc_pin : 1.17127e-16 < arcCost phase-benchmark ∧ ∃ w, HasDerivAt arcCost w phase ∧ w ∈ Ioo (2.60e-16:ℝ) 2.602e-16 :=
  InnerPaper.Near.TrialGrid.Exact.actual_twelve
end Wits.Gaussian.V14.Split
