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

def itemJ432N03 := (xs432.drop 0 |>.take 3)
noncomputable def massJ432N03 : Nat :=
  ((itemJ432N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10752)) 0)
theorem okJ432N03 : paired cooling H K 10752 itemJ432N03 = (massJ432N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ435N03 := (xs432.drop 3 |>.take 3)
noncomputable def massJ435N03 : Nat :=
  ((itemJ435N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10752)) 0)
theorem okJ435N03 : paired cooling H K 10752 itemJ435N03 = (massJ435N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ438N03 := (xs432.drop 6 |>.take 3)
noncomputable def massJ438N03 : Nat :=
  ((itemJ438N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10754)) 0)
theorem okJ438N03 : paired cooling H K 10754 itemJ438N03 = (massJ438N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ441N03 := (xs432.drop 9 |>.take 3)
noncomputable def massJ441N03 : Nat :=
  ((itemJ441N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10755)) 0)
theorem okJ441N03 : paired cooling H K 10755 itemJ441N03 = (massJ441N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ444N03 := (xs444.drop 0 |>.take 3)
noncomputable def massJ444N03 : Nat :=
  ((itemJ444N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10757)) 0)
theorem okJ444N03 : paired cooling H K 10757 itemJ444N03 = (massJ444N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ447N03 := (xs444.drop 3 |>.take 3)
noncomputable def massJ447N03 : Nat :=
  ((itemJ447N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10760)) 0)
theorem okJ447N03 : paired cooling H K 10760 itemJ447N03 = (massJ447N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ450N03 := (xs444.drop 6 |>.take 3)
noncomputable def massJ450N03 : Nat :=
  ((itemJ450N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10763)) 0)
theorem okJ450N03 : paired cooling H K 10763 itemJ450N03 = (massJ450N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ453N03 := (xs444.drop 9 |>.take 3)
noncomputable def massJ453N03 : Nat :=
  ((itemJ453N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 10766)) 0)
theorem okJ453N03 : paired cooling H K 10766 itemJ453N03 = (massJ453N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
