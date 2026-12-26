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

def itemJ312N03 := (xs312.drop 0 |>.take 3)
noncomputable def massJ312N03 : Nat :=
  ((itemJ312N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7887)) 0)
theorem okJ312N03 : paired cooling H K 7887 itemJ312N03 = (massJ312N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ315N03 := (xs312.drop 3 |>.take 3)
noncomputable def massJ315N03 : Nat :=
  ((itemJ315N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7890)) 0)
theorem okJ315N03 : paired cooling H K 7890 itemJ315N03 = (massJ315N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ318N03 := (xs312.drop 6 |>.take 3)
noncomputable def massJ318N03 : Nat :=
  ((itemJ318N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7893)) 0)
theorem okJ318N03 : paired cooling H K 7893 itemJ318N03 = (massJ318N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ321N03 := (xs312.drop 9 |>.take 3)
noncomputable def massJ321N03 : Nat :=
  ((itemJ321N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7895)) 0)
theorem okJ321N03 : paired cooling H K 7895 itemJ321N03 = (massJ321N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ324N03 := (xs324.drop 0 |>.take 3)
noncomputable def massJ324N03 : Nat :=
  ((itemJ324N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7898)) 0)
theorem okJ324N03 : paired cooling H K 7898 itemJ324N03 = (massJ324N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ327N03 := (xs324.drop 3 |>.take 3)
noncomputable def massJ327N03 : Nat :=
  ((itemJ327N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7900)) 0)
theorem okJ327N03 : paired cooling H K 7900 itemJ327N03 = (massJ327N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ330N03 := (xs324.drop 6 |>.take 3)
noncomputable def massJ330N03 : Nat :=
  ((itemJ330N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7901)) 0)
theorem okJ330N03 : paired cooling H K 7901 itemJ330N03 = (massJ330N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ333N03 := (xs324.drop 9 |>.take 3)
noncomputable def massJ333N03 : Nat :=
  ((itemJ333N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7902)) 0)
theorem okJ333N03 : paired cooling H K 7902 itemJ333N03 = (massJ333N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
