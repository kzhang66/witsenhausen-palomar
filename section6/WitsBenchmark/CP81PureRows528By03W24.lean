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

def itemJ528N03 := (xs528.drop 0 |>.take 3)
noncomputable def massJ528N03 : Nat :=
  ((itemJ528N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13019)) 0)
theorem okJ528N03 : paired cooling H K 13019 itemJ528N03 = (massJ528N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ531N03 := (xs528.drop 3 |>.take 3)
noncomputable def massJ531N03 : Nat :=
  ((itemJ531N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13020)) 0)
theorem okJ531N03 : paired cooling H K 13020 itemJ531N03 = (massJ531N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ534N03 := (xs528.drop 6 |>.take 3)
noncomputable def massJ534N03 : Nat :=
  ((itemJ534N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13020)) 0)
theorem okJ534N03 : paired cooling H K 13020 itemJ534N03 = (massJ534N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ537N03 := (xs528.drop 9 |>.take 3)
noncomputable def massJ537N03 : Nat :=
  ((itemJ537N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13021)) 0)
theorem okJ537N03 : paired cooling H K 13021 itemJ537N03 = (massJ537N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ540N03 := (xs540.drop 0 |>.take 3)
noncomputable def massJ540N03 : Nat :=
  ((itemJ540N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13022)) 0)
theorem okJ540N03 : paired cooling H K 13022 itemJ540N03 = (massJ540N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ543N03 := (xs540.drop 3 |>.take 3)
noncomputable def massJ543N03 : Nat :=
  ((itemJ543N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13023)) 0)
theorem okJ543N03 : paired cooling H K 13023 itemJ543N03 = (massJ543N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ546N03 := (xs540.drop 6 |>.take 3)
noncomputable def massJ546N03 : Nat :=
  ((itemJ546N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13024)) 0)
theorem okJ546N03 : paired cooling H K 13024 itemJ546N03 = (massJ546N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ549N03 := (xs540.drop 9 |>.take 3)
noncomputable def massJ549N03 : Nat :=
  ((itemJ549N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 13025)) 0)
theorem okJ549N03 : paired cooling H K 13025 itemJ549N03 = (massJ549N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
