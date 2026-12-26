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

def itemJ096N03 := (xs96.drop 0 |>.take 3)
noncomputable def massJ096N03 : Nat :=
  ((itemJ096N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4231)) 0)
theorem okJ096N03 : paired cooling H K 4231 itemJ096N03 = (massJ096N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ099N03 := (xs96.drop 3 |>.take 3)
noncomputable def massJ099N03 : Nat :=
  ((itemJ099N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4231)) 0)
theorem okJ099N03 : paired cooling H K 4231 itemJ099N03 = (massJ099N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ102N03 := (xs96.drop 6 |>.take 3)
noncomputable def massJ102N03 : Nat :=
  ((itemJ102N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4232)) 0)
theorem okJ102N03 : paired cooling H K 4232 itemJ102N03 = (massJ102N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ105N03 := (xs96.drop 9 |>.take 3)
noncomputable def massJ105N03 : Nat :=
  ((itemJ105N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4234)) 0)
theorem okJ105N03 : paired cooling H K 4234 itemJ105N03 = (massJ105N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ108N03 := (xs108.drop 0 |>.take 3)
noncomputable def massJ108N03 : Nat :=
  ((itemJ108N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4236)) 0)
theorem okJ108N03 : paired cooling H K 4236 itemJ108N03 = (massJ108N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ111N03 := (xs108.drop 3 |>.take 3)
noncomputable def massJ111N03 : Nat :=
  ((itemJ111N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4239)) 0)
theorem okJ111N03 : paired cooling H K 4239 itemJ111N03 = (massJ111N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ114N03 := (xs108.drop 6 |>.take 3)
noncomputable def massJ114N03 : Nat :=
  ((itemJ114N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4242)) 0)
theorem okJ114N03 : paired cooling H K 4242 itemJ114N03 = (massJ114N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ117N03 := (xs108.drop 9 |>.take 3)
noncomputable def massJ117N03 : Nat :=
  ((itemJ117N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 4245)) 0)
theorem okJ117N03 : paired cooling H K 4245 itemJ117N03 = (massJ117N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
