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

def itemJ264N03 := (xs264.drop 0 |>.take 3)
noncomputable def massJ264N03 : Nat :=
  ((itemJ264N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7000)) 0)
theorem okJ264N03 : paired cooling H K 7000 itemJ264N03 = (massJ264N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ267N03 := (xs264.drop 3 |>.take 3)
noncomputable def massJ267N03 : Nat :=
  ((itemJ267N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7003)) 0)
theorem okJ267N03 : paired cooling H K 7003 itemJ267N03 = (massJ267N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ270N03 := (xs264.drop 6 |>.take 3)
noncomputable def massJ270N03 : Nat :=
  ((itemJ270N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7006)) 0)
theorem okJ270N03 : paired cooling H K 7006 itemJ270N03 = (massJ270N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ273N03 := (xs264.drop 9 |>.take 3)
noncomputable def massJ273N03 : Nat :=
  ((itemJ273N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7009)) 0)
theorem okJ273N03 : paired cooling H K 7009 itemJ273N03 = (massJ273N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ276N03 := (xs276.drop 0 |>.take 3)
noncomputable def massJ276N03 : Nat :=
  ((itemJ276N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7011)) 0)
theorem okJ276N03 : paired cooling H K 7011 itemJ276N03 = (massJ276N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ279N03 := (xs276.drop 3 |>.take 3)
noncomputable def massJ279N03 : Nat :=
  ((itemJ279N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7013)) 0)
theorem okJ279N03 : paired cooling H K 7013 itemJ279N03 = (massJ279N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ282N03 := (xs276.drop 6 |>.take 3)
noncomputable def massJ282N03 : Nat :=
  ((itemJ282N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7014)) 0)
theorem okJ282N03 : paired cooling H K 7014 itemJ282N03 = (massJ282N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ285N03 := (xs276.drop 9 |>.take 3)
noncomputable def massJ285N03 : Nat :=
  ((itemJ285N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 7015)) 0)
theorem okJ285N03 : paired cooling H K 7015 itemJ285N03 = (massJ285N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
