/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E19SiteCert_T
public import WitsBenchmark.E19ProdSide

@[expose] public section

/-! The generic trial family of a window: the kernel tests of the table (`testOK`, `cellOK`, `sideOK`, `cutsOK`)
and the certificate `Cert` give the project's `Table` at every `(t,a)`. -/
namespace W19.Cube
open Finset
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian (Parameters)
open Wits.Gaussian.V13.Flow (Joined)
open Wits.Gaussian.V14.Outer (Polynomial)
open Wits.Gaussian.V14.Outer.Debit.Moving.Zone (qentry)
open W19.Table (fam family_covers family_masses family_slopes family_weights)
local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel
local notation "PTable" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Table

/-- Masses and deviations of the records of cell `i`, as read by `sideOK`. -/
def massZ (Z : ℕ → List Rec.Site) (i k : ℕ) : ℤ := ((Z i).getD k Rec.zeroSite).m
def devZ (Z : ℕ → List Rec.Site) (i k : ℕ) : ℤ := ((Z i).getD k Rec.zeroSite).d



end W19.Cube
