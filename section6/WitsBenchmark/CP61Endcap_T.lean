/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP60Switch

@[expose] public section

/-! The wide trial keeps the two fifth branches. They have the same
interior cuts as the physical grid, so the residual and the exit test
apply without knowing the location of either sixth cut. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 55000
set_option maxHeartbeats 24000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ r a q : ℝ} {c : Fin 14 → ℝ}


def preserve13 (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) :=
  ∃ S, Eligible classical c (centers Outer.Wide13.cells (Outer.Wide13.argument θ)) S ∧
    Outer.fittedJ (classical.source.restrict (Icc (-49.4) 49.4)) 0.04 S ≤
      classical.optimum + 2*Fill.wide classical ∧
    ∀ k, EqOn (orient k S) (orient k T) (Ioo (fourth k c) (previous k c))





end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid

end
