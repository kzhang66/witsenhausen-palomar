/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.WinWide

@[expose] public section

/-! The kernel tests of a merged arc window and of the one wide window, and the table theorems: the integer certificate of one
window gives the project's `Table` at every phase of the wider interval. Lifts, scales and cut selection are those of the
representative; only the affine window of the table (`windowOK`) changes. The predictor is the exact node of the phase itself
(`θ₀ = θ`), so the old width condition `|θ-θ₀| ≤ 0.0525` of the pruning theorem is void. -/
namespace W19.Table
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian.V14.Outer (Arc.cuts Arc.cells Wide13.cuts Wide13.cells Rows.Twelve.matrix Rows.Twelve.velocity Lift.matrix)
open Wits.Gaussian.V14.Outer.Debit.Moving (shortSel longSel)
open Wits.Gaussian.V14.Outer.Debit.Moving.Layer (longSpeed)
/-- The table is the one of the 12-cell family on the old windows `A,…,A+F-1`, with the lifts of window `r`. -/
noncomputable def mergeOK (T : Table) (A F : ℕ) (r : Fin 32) : Bool :=
  T.holds Arc.cuts Arc.cells shortSel (Rows.Twelve.matrix r) && Nat.beq T.lexp 87 &&
  T.capOK Rows.Twelve.velocity &&
  T.windowOK (3355*(F:ℤ)) 64000 (3355*(2*(A:ℤ)+F)) 64000 (6710*(F:ℤ)*10^17) (64000*phaseZ)
    (6710*(2*(A:ℤ)+F)*10^17-64000*phaseZ) (64000*phaseZ)
/-- The table is the one of the wide 13-cell family on `|θ-phase| ≤ 0.021`. -/
def nearOK (T : Table) : Bool :=
  T.holds Wide13.cuts Wide13.cells longSel Lift.matrix && Nat.beq T.lexp 105 && T.capOK longSpeed &&
  T.windowOK 21 1000 0 1 21 160 0 1
end W19.Table

namespace W19.Cube
open Finset
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian (Parameters)
open Wits.Gaussian.V14.Outer (Arc.cuts Arc.cells Arc.argument Wide13.cuts Wide13.cells Wide13.argument
  Rows.Twelve.matrix Lift.matrix)
open Wits.Gaussian.V14.Outer.Debit (phase)
open Wits.Gaussian.V14.Outer.Debit.Moving (shortSel longSel Short Long)
open Wits.Gaussian.V14.Outer.Debit.Moving.Trial (shortTrial wideTrial short_grid wide_grid)
open Wits.Gaussian.V14.Outer.Debit.Moving.Zone (qentry arcInt wideInt arcLambda wideLambda extraction
  twelve_register wide_register)
open W19.Table (fam holds_ok cap_ok window_ok phaseZ phaseZ_eq)
local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel
local notation "PTable" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Table

section
end

/-! ### The runs -/
open Wits.Gaussian.V14.MovingPanels (own twelve thirteen checkedEarly checkedNear)
open Wits.Gaussian.V14.Merge (NearWindow)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate (node12 nodeWide)

end W19.Cube

