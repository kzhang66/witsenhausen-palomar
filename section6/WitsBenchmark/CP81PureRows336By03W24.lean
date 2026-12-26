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

def itemJ336N03 := (xs336.drop 0 |>.take 3)
noncomputable def massJ336N03 : Nat :=
  ((itemJ336N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8781)) 0)
theorem okJ336N03 : paired cooling H K 8781 itemJ336N03 = (massJ336N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ339N03 := (xs336.drop 3 |>.take 3)
noncomputable def massJ339N03 : Nat :=
  ((itemJ339N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8781)) 0)
theorem okJ339N03 : paired cooling H K 8781 itemJ339N03 = (massJ339N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ342N03 := (xs336.drop 6 |>.take 3)
noncomputable def massJ342N03 : Nat :=
  ((itemJ342N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8782)) 0)
theorem okJ342N03 : paired cooling H K 8782 itemJ342N03 = (massJ342N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ345N03 := (xs336.drop 9 |>.take 3)
noncomputable def massJ345N03 : Nat :=
  ((itemJ345N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8784)) 0)
theorem okJ345N03 : paired cooling H K 8784 itemJ345N03 = (massJ345N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ348N03 := (xs348.drop 0 |>.take 3)
noncomputable def massJ348N03 : Nat :=
  ((itemJ348N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8786)) 0)
theorem okJ348N03 : paired cooling H K 8786 itemJ348N03 = (massJ348N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ351N03 := (xs348.drop 3 |>.take 3)
noncomputable def massJ351N03 : Nat :=
  ((itemJ351N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8788)) 0)
theorem okJ351N03 : paired cooling H K 8788 itemJ351N03 = (massJ351N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ354N03 := (xs348.drop 6 |>.take 3)
noncomputable def massJ354N03 : Nat :=
  ((itemJ354N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8791)) 0)
theorem okJ354N03 : paired cooling H K 8791 itemJ354N03 = (massJ354N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ357N03 := (xs348.drop 9 |>.take 3)
noncomputable def massJ357N03 : Nat :=
  ((itemJ357N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8794)) 0)
theorem okJ357N03 : paired cooling H K 8794 itemJ357N03 = (massJ357N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
