/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreTheorem_T
public import WitsBenchmark.V14PhaseNodes
public import WitsBenchmark.V14PhaseMassChecked
public import WitsBenchmark.V14OuterE22Rows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
set_option maxRecDepth 22000
set_option maxHeartbeats 8600000
variable {T h : ℝ → ℝ} {θ x : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

theorem same_knots : ∀ i, Outer.Local13.cuts i = arcColumns (initial i) ∧
    (arcColumns (initial i)).length = 21 := by decide +kernel

theorem same_tables : ∀ i, (Outer.Local13.cells i).length = 11 ∧
    ∀ k : Fin 11, (Outer.Local13.cells i).getD k.val [] = coeffRow i k ∧
      (coeffRow i k).length = 21 ∧ Outer.Lift.matrix i k = atIndex (liftRows i) k.val := by
  decide +kernel

theorem chebyshev (k : ℕ) (x : ℝ) : Outer.cheb k x = V13.FixedPath.cheb k x := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k h₁ h₂ => rw [Outer.recur,V13.FixedPath.recur,h₁,h₂]

end Wits.Gaussian.V14.Inward.Reach.Joint
