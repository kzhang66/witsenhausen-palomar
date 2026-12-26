/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.ClmReach_S
public import WitsBenchmark.E19Speed
public import WitsBenchmark.E19Motion
public import WitsBenchmark.E17TabEnd_T

@[expose] public section

/-! The same statements with E.17 in the weaker form `actualReads` (no table of published rows).
The premise is used only through: `Travel.Read.outray`, `Read.nearest_phase`, `Travel.Read.short`, `Travel.Read.shores`,
`Travel.Read.first_fill`, `Read.changed_from_phase`, `Read.terminal_of_rows`, `Read.actual_setup`,
`Read.actual_from_own_rows` and `Read.motion_from_table`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Claims
open Parameters Reference Trace
open Reach Remote MatrixProof Joint Outer.Debit
open InnerPaper.Near InnerPaper.Near.TrialGrid InnerPaper.Near.TrialGrid.Travel
set_option maxHeartbeats 11000000
set_option maxRecDepth 60000
set_option autoImplicit false
set_option Elab.async false
variable {S T h : ℝ → ℝ} {θ : ℝ}


theorem five_displacements_reads {x : Fin 14 → ℝ}
    (h : InnerPaper.Near.Read.ActualRows T θ x) : InnerPaper.Near.Read.FiveDisplacements T θ x := by
  refine ⟨h.close,?_,h.right,h.left,h.outward⟩
  intro i hi
  exact h.seven i (by omega) (by omega) (by omega)





end Wits.Gaussian.V14.Inward.Jumps.Claims
end
