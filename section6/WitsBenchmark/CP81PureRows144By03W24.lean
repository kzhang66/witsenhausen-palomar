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

def itemJ144N03 := (xs144.drop 0 |>.take 3)
noncomputable def massJ144N03 : Nat :=
  ((itemJ144N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5186)) 0)
theorem okJ144N03 : paired cooling H K 5186 itemJ144N03 = (massJ144N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ147N03 := (xs144.drop 3 |>.take 3)
noncomputable def massJ147N03 : Nat :=
  ((itemJ147N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5187)) 0)
theorem okJ147N03 : paired cooling H K 5187 itemJ147N03 = (massJ147N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ150N03 := (xs144.drop 6 |>.take 3)
noncomputable def massJ150N03 : Nat :=
  ((itemJ150N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5188)) 0)
theorem okJ150N03 : paired cooling H K 5188 itemJ150N03 = (massJ150N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ153N03 := (xs144.drop 9 |>.take 3)
noncomputable def massJ153N03 : Nat :=
  ((itemJ153N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5189)) 0)
theorem okJ153N03 : paired cooling H K 5189 itemJ153N03 = (massJ153N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ156N03 := (xs156.drop 0 |>.take 3)
noncomputable def massJ156N03 : Nat :=
  ((itemJ156N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5192)) 0)
theorem okJ156N03 : paired cooling H K 5192 itemJ156N03 = (massJ156N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ159N03 := (xs156.drop 3 |>.take 3)
noncomputable def massJ159N03 : Nat :=
  ((itemJ159N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5194)) 0)
theorem okJ159N03 : paired cooling H K 5194 itemJ159N03 = (massJ159N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ162N03 := (xs156.drop 6 |>.take 3)
noncomputable def massJ162N03 : Nat :=
  ((itemJ162N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5197)) 0)
theorem okJ162N03 : paired cooling H K 5197 itemJ162N03 = (massJ162N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ165N03 := (xs156.drop 9 |>.take 3)
noncomputable def massJ165N03 : Nat :=
  ((itemJ165N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 5200)) 0)
theorem okJ165N03 : paired cooling H K 5200 itemJ165N03 = (massJ165N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
