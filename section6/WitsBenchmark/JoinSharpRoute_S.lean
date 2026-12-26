/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewAnchorLedger
public import WitsBenchmark.V14RefAnchor
public import WitsBenchmark.BpRunB
public import WitsBenchmark.EQz_T

@[expose] public section

/-! The full conclusion of Theorem 6.1 for every optimal pair from one structural input, the original
front coverage. Phase samples, the panel price, the anchor price and the endpoint tests are closed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open Phase.Hessian.Tight Phase.Hessian.LedgerGrid
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000
set_option Elab.async false
variable {S h : ℝ → ℝ}

theorem sharp_facts : Bp.S.PhaseFacts := Bp.S.facts
theorem sharp_panel : PanelPrice := Bp.O.panel

/-- Benchmark enclosure and anchor price, from the closed interior arc. -/
theorem sharp_anchor : ReferenceInterval benchmark ∧
    benchmark-Rule.centralOpt < 4.32112013e-23 :=
  ⟨Reference.Rule.Block.Half.eq_6_3,(Reference.Rule.Block.Half.eq_S2_1
    (Reference.Rule.Block.Half.price_of_interior Reference.Rule.Block.interior_realized)).2⟩

end Wits.Gaussian.V14.Inward.Jumps

