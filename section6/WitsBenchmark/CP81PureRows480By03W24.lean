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

def itemJ480N03 := (xs480.drop 0 |>.take 3)
noncomputable def massJ480N03 : Nat :=
  ((itemJ480N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11843)) 0)
theorem okJ480N03 : paired cooling H K 11843 itemJ480N03 = (massJ480N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ483N03 := (xs480.drop 3 |>.take 3)
noncomputable def massJ483N03 : Nat :=
  ((itemJ483N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11843)) 0)
theorem okJ483N03 : paired cooling H K 11843 itemJ483N03 = (massJ483N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ486N03 := (xs480.drop 6 |>.take 3)
noncomputable def massJ486N03 : Nat :=
  ((itemJ486N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11845)) 0)
theorem okJ486N03 : paired cooling H K 11845 itemJ486N03 = (massJ486N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ489N03 := (xs480.drop 9 |>.take 3)
noncomputable def massJ489N03 : Nat :=
  ((itemJ489N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11846)) 0)
theorem okJ489N03 : paired cooling H K 11846 itemJ489N03 = (massJ489N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ492N03 := (xs492.drop 0 |>.take 3)
noncomputable def massJ492N03 : Nat :=
  ((itemJ492N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11848)) 0)
theorem okJ492N03 : paired cooling H K 11848 itemJ492N03 = (massJ492N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ495N03 := (xs492.drop 3 |>.take 3)
noncomputable def massJ495N03 : Nat :=
  ((itemJ495N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11851)) 0)
theorem okJ495N03 : paired cooling H K 11851 itemJ495N03 = (massJ495N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ498N03 := (xs492.drop 6 |>.take 3)
noncomputable def massJ498N03 : Nat :=
  ((itemJ498N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11854)) 0)
theorem okJ498N03 : paired cooling H K 11854 itemJ498N03 = (massJ498N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ501N03 := (xs492.drop 9 |>.take 3)
noncomputable def massJ501N03 : Nat :=
  ((itemJ501N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11857)) 0)
theorem okJ501N03 : paired cooling H K 11857 itemJ501N03 = (massJ501N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
