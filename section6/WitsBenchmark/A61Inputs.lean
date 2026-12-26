/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SplitNine_T
public import WitsBenchmark.BpEdge

@[expose] public section

/-! The three numerical inputs of Theorem 6.1 on the soft route, as named propositions.
`E17Reads` is Proposition E.17 in the form used later, `E18Rows` the part of E.18, `E19Windows` the ten windows of E.19. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Split
open Parameters Reference Inward Inward.Reach Inward.Reach.Joint Outer.Debit Moving Moving.Trial
open Inward.Jumps Inward.Jumps.Claims
open InnerPaper.Near InnerPaper.Near.TrialGrid
open Need (WideSoft LateArc)
set_option maxHeartbeats 17000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
/-- E.17: the certified reads. -/
def E17Reads : Prop := actualReads
/-- E.18 without the derivative at the pin: curvature and rows of the wide family for |t-phase| ≤ 0.021. -/
def WideRows : Prop := (∀ t, |t-phase| ≤ 0.021 → DifferentiableAt ℝ wideCost t ∧
    DifferentiableAt ℝ (deriv wideCost) t ∧ |deriv (deriv wideCost) t - 2.1275e-7| ≤ 9e-9) ∧
  ∀ t, |t-phase| ≤ 0.021 → StaticChecks classical 49.4 (Moving.Trial.wide t) Outer.Wide13.cells (Outer.Wide13.argument t)
      longSel (wideCuts t) 3e-12 3e-12
/-- E.18: price of the arc, sharp rows from 3.1838 on, coarse rows before, the wide family. -/
def E18Rows : Prop := ArcPrice ∧ LateRows 3.1838 ∧ EarlyLoose 3.1838 ∧ WideRows
/-- E.19: six weak windows, the old windows 30 and 31, one wide window, the motion window. -/
def E19Windows : Prop :=
  (∀ g : Fin 6, ∃ rows, Merge.WeakWindow (Merge.weak g).1 (Merge.weak g).2.1 (Merge.weak g).2.2 rows) ∧
  LateArc ∧ (∃ rows, Merge.NearWindow rows) ∧ ∃ rows, Common.Shell.MotionWindow rows
end Wits.Gaussian.V14.Split
end
