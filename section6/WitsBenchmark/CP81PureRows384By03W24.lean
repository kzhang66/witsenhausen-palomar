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

def itemJ384N03 := (xs384.drop 0 |>.take 3)
noncomputable def massJ384N03 : Nat :=
  ((itemJ384N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9736)) 0)
theorem okJ384N03 : paired cooling H K 9736 itemJ384N03 = (massJ384N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ387N03 := (xs384.drop 3 |>.take 3)
noncomputable def massJ387N03 : Nat :=
  ((itemJ387N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9736)) 0)
theorem okJ387N03 : paired cooling H K 9736 itemJ387N03 = (massJ387N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ390N03 := (xs384.drop 6 |>.take 3)
noncomputable def massJ390N03 : Nat :=
  ((itemJ390N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9737)) 0)
theorem okJ390N03 : paired cooling H K 9737 itemJ390N03 = (massJ390N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ393N03 := (xs384.drop 9 |>.take 3)
noncomputable def massJ393N03 : Nat :=
  ((itemJ393N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9739)) 0)
theorem okJ393N03 : paired cooling H K 9739 itemJ393N03 = (massJ393N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ396N03 := (xs396.drop 0 |>.take 3)
noncomputable def massJ396N03 : Nat :=
  ((itemJ396N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9741)) 0)
theorem okJ396N03 : paired cooling H K 9741 itemJ396N03 = (massJ396N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ399N03 := (xs396.drop 3 |>.take 3)
noncomputable def massJ399N03 : Nat :=
  ((itemJ399N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9743)) 0)
theorem okJ399N03 : paired cooling H K 9743 itemJ399N03 = (massJ399N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ402N03 := (xs396.drop 6 |>.take 3)
noncomputable def massJ402N03 : Nat :=
  ((itemJ402N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9746)) 0)
theorem okJ402N03 : paired cooling H K 9746 itemJ402N03 = (massJ402N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ405N03 := (xs396.drop 9 |>.take 3)
noncomputable def massJ405N03 : Nat :=
  ((itemJ405N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9749)) 0)
theorem okJ405N03 : paired cooling H K 9749 itemJ405N03 = (massJ405N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
