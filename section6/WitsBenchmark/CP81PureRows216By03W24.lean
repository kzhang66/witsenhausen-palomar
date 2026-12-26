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

def itemJ216N03 := (xs216.drop 0 |>.take 3)
noncomputable def massJ216N03 : Nat :=
  ((itemJ216N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6113)) 0)
theorem okJ216N03 : paired cooling H K 6113 itemJ216N03 = (massJ216N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ219N03 := (xs216.drop 3 |>.take 3)
noncomputable def massJ219N03 : Nat :=
  ((itemJ219N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6116)) 0)
theorem okJ219N03 : paired cooling H K 6116 itemJ219N03 = (massJ219N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ222N03 := (xs216.drop 6 |>.take 3)
noncomputable def massJ222N03 : Nat :=
  ((itemJ222N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6119)) 0)
theorem okJ222N03 : paired cooling H K 6119 itemJ222N03 = (massJ222N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ225N03 := (xs216.drop 9 |>.take 3)
noncomputable def massJ225N03 : Nat :=
  ((itemJ225N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6122)) 0)
theorem okJ225N03 : paired cooling H K 6122 itemJ225N03 = (massJ225N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ228N03 := (xs228.drop 0 |>.take 3)
noncomputable def massJ228N03 : Nat :=
  ((itemJ228N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6124)) 0)
theorem okJ228N03 : paired cooling H K 6124 itemJ228N03 = (massJ228N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ231N03 := (xs228.drop 3 |>.take 3)
noncomputable def massJ231N03 : Nat :=
  ((itemJ231N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6126)) 0)
theorem okJ231N03 : paired cooling H K 6126 itemJ231N03 = (massJ231N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ234N03 := (xs228.drop 6 |>.take 3)
noncomputable def massJ234N03 : Nat :=
  ((itemJ234N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6127)) 0)
theorem okJ234N03 : paired cooling H K 6127 itemJ234N03 = (massJ234N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ237N03 := (xs228.drop 9 |>.take 3)
noncomputable def massJ237N03 : Nat :=
  ((itemJ237N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 6128)) 0)
theorem okJ237N03 : paired cooling H K 6128 itemJ237N03 = (massJ237N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
