/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP55Even_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Ranking
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 28000000
set_option Elab.async false
variable {T : ℝ → ℝ} {θ : ℝ} {v : Fin 14 → ℝ}

def central_span (r : Outer.Ranking.Entry) :=
  if r.index = 263 then decide (r.lh ≤ Outer.Ranking.Den*6695000 ∧
    Outer.Ranking.Den*6568000 ≤ r.rl ∧ r.rh ≤ Outer.Ranking.Den*6766000)
  else true






end Wits.Gaussian.V14.InnerPaper.Near
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

open V13.FixedPath.WideSample


end Wits.Gaussian.V14.Inward.Jumps
end
