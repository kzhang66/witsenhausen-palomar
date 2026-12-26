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

def itemJ456N03 := (xs456.drop 0 |>.take 3)
noncomputable def massJ456N03 : Nat :=
  ((itemJ456N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10769)) 0)
theorem okJ456N03 : paired cooling H K 10769 itemJ456N03 = (massJ456N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ459N03 := (xs456.drop 3 |>.take 3)
noncomputable def massJ459N03 : Nat :=
  ((itemJ459N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10772)) 0)
theorem okJ459N03 : paired cooling H K 10772 itemJ459N03 = (massJ459N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ462N03 := (xs456.drop 6 |>.take 3)
noncomputable def massJ462N03 : Nat :=
  ((itemJ462N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10775)) 0)
theorem okJ462N03 : paired cooling H K 10775 itemJ462N03 = (massJ462N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ465N03 := (xs456.drop 9 |>.take 3)
noncomputable def massJ465N03 : Nat :=
  ((itemJ465N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10778)) 0)
theorem okJ465N03 : paired cooling H K 10778 itemJ465N03 = (massJ465N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ468N03 := (xs468.drop 0 |>.take 3)
noncomputable def massJ468N03 : Nat :=
  ((itemJ468N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10781)) 0)
theorem okJ468N03 : paired cooling H K 10781 itemJ468N03 = (massJ468N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ471N03 := (xs468.drop 3 |>.take 3)
noncomputable def massJ471N03 : Nat :=
  ((itemJ471N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10783)) 0)
theorem okJ471N03 : paired cooling H K 10783 itemJ471N03 = (massJ471N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ474N03 := (xs468.drop 6 |>.take 3)
noncomputable def massJ474N03 : Nat :=
  ((itemJ474N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10784)) 0)
theorem okJ474N03 : paired cooling H K 10784 itemJ474N03 = (massJ474N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ477N03 := (xs468.drop 9 |>.take 3)
noncomputable def massJ477N03 : Nat :=
  ((itemJ477N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10785)) 0)
theorem okJ477N03 : paired cooling H K 10785 itemJ477N03 = (massJ477N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
