/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81Light_M
public import WitsBenchmark.CP81PureTable
public import WitsBenchmark.NatLit
public meta import Lean.Elab.Command
public meta import WitsBenchmark.CP81Light_M
public meta import WitsBenchmark.CP81PureTable
public meta import WitsBenchmark.NatLit

@[expose] public section

namespace Wits.Gaussian.V14.Phase.Light.Packed
open Wits.Gaussian.V14.Phase
set_option maxRecDepth 60000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 5000
set_option Elab.async false
set_option autoImplicit false

def itemJ240N03 := (xs240.drop 0 |>.take 3)
noncomputable def massJ240N03 : Nat :=
  ((itemJ240N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6984)) 0)
theorem okJ240N03 : paired cooling H K 6984 itemJ240N03 = (massJ240N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ243N03 := (xs240.drop 3 |>.take 3)
noncomputable def massJ243N03 : Nat :=
  ((itemJ243N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6984)) 0)
theorem okJ243N03 : paired cooling H K 6984 itemJ243N03 = (massJ243N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ246N03 := (xs240.drop 6 |>.take 3)
noncomputable def massJ246N03 : Nat :=
  ((itemJ246N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6985)) 0)
theorem okJ246N03 : paired cooling H K 6985 itemJ246N03 = (massJ246N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ249N03 := (xs240.drop 9 |>.take 3)
noncomputable def massJ249N03 : Nat :=
  ((itemJ249N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6987)) 0)
theorem okJ249N03 : paired cooling H K 6987 itemJ249N03 = (massJ249N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ252N03 := (xs252.drop 0 |>.take 3)
noncomputable def massJ252N03 : Nat :=
  ((itemJ252N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6989)) 0)
theorem okJ252N03 : paired cooling H K 6989 itemJ252N03 = (massJ252N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ255N03 := (xs252.drop 3 |>.take 3)
noncomputable def massJ255N03 : Nat :=
  ((itemJ255N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6991)) 0)
theorem okJ255N03 : paired cooling H K 6991 itemJ255N03 = (massJ255N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ258N03 := (xs252.drop 6 |>.take 3)
noncomputable def massJ258N03 : Nat :=
  ((itemJ258N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6994)) 0)
theorem okJ258N03 : paired cooling H K 6994 itemJ258N03 = (massJ258N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ261N03 := (xs252.drop 9 |>.take 3)
noncomputable def massJ261N03 : Nat :=
  ((itemJ261N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6997)) 0)
theorem okJ261N03 : paired cooling H K 6997 itemJ261N03 = (massJ261N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
