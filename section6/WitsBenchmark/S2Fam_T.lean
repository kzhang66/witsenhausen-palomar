/- Part of the Lean 4.36 version of the v14 development. -/
module
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.List.Forall2
public import Mathlib.Tactic.GCongr
public import WitsBenchmark.S3Cloud

@[expose] public section

/-! Layer 'tables', part 18: the results in the form that the layer 'outputs' uses: `g.grid`, `g.gridTotal`, `RowPoly`. -/
set_option autoImplicit false
namespace Wits.Gaussian.V14.Interpolation.NodeEval.Tabs
open Finset V13.FixedPath V13.Flow
open Bernstein.Tables (cutPos cutVel density blend Family)
open Bernstein.Tables.Family (ok centerRange)


theorem finRange_sum {m : ℕ} (f : Fin m → ℝ) : ((List.finRange m).reverse.map f).sum = ∑ i, f i := by
  rw [List.map_reverse,List.sum_reverse,←List.ofFn_eq_map,List.sum_ofFn]

variable {m n : ℕ} {D B : ℝ} {g : Family m}



/-- The constant between the sums of the evaluator and `gridTotal`; it is `20 π`. -/
noncomputable def scaleT : ℝ := 10/Bernstein.Arithmetic.unit*(1/unitFactor)








end Wits.Gaussian.V14.Interpolation.NodeEval.Tabs
