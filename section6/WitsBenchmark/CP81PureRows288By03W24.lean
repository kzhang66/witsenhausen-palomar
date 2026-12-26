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

def itemJ288N03 := (xs288.drop 0 |>.take 3)
noncomputable def massJ288N03 : Nat :=
  ((itemJ288N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7870)) 0)
theorem okJ288N03 : paired cooling H K 7870 itemJ288N03 = (massJ288N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ291N03 := (xs288.drop 3 |>.take 3)
noncomputable def massJ291N03 : Nat :=
  ((itemJ291N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7871)) 0)
theorem okJ291N03 : paired cooling H K 7871 itemJ291N03 = (massJ291N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ294N03 := (xs288.drop 6 |>.take 3)
noncomputable def massJ294N03 : Nat :=
  ((itemJ294N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7872)) 0)
theorem okJ294N03 : paired cooling H K 7872 itemJ294N03 = (massJ294N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ297N03 := (xs288.drop 9 |>.take 3)
noncomputable def massJ297N03 : Nat :=
  ((itemJ297N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7873)) 0)
theorem okJ297N03 : paired cooling H K 7873 itemJ297N03 = (massJ297N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ300N03 := (xs300.drop 0 |>.take 3)
noncomputable def massJ300N03 : Nat :=
  ((itemJ300N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7875)) 0)
theorem okJ300N03 : paired cooling H K 7875 itemJ300N03 = (massJ300N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ303N03 := (xs300.drop 3 |>.take 3)
noncomputable def massJ303N03 : Nat :=
  ((itemJ303N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7878)) 0)
theorem okJ303N03 : paired cooling H K 7878 itemJ303N03 = (massJ303N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ306N03 := (xs300.drop 6 |>.take 3)
noncomputable def massJ306N03 : Nat :=
  ((itemJ306N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7881)) 0)
theorem okJ306N03 : paired cooling H K 7881 itemJ306N03 = (massJ306N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ309N03 := (xs300.drop 9 |>.take 3)
noncomputable def massJ309N03 : Nat :=
  ((itemJ309N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7884)) 0)
theorem okJ309N03 : paired cooling H K 7884 itemJ309N03 = (massJ309N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
