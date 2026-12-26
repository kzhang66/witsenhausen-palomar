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

def itemJ504N03 := (xs504.drop 0 |>.take 3)
noncomputable def massJ504N03 : Nat :=
  ((itemJ504N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11861)) 0)
theorem okJ504N03 : paired cooling H K 11861 itemJ504N03 = (massJ504N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ507N03 := (xs504.drop 3 |>.take 3)
noncomputable def massJ507N03 : Nat :=
  ((itemJ507N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11864)) 0)
theorem okJ507N03 : paired cooling H K 11864 itemJ507N03 = (massJ507N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ510N03 := (xs504.drop 6 |>.take 3)
noncomputable def massJ510N03 : Nat :=
  ((itemJ510N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11867)) 0)
theorem okJ510N03 : paired cooling H K 11867 itemJ510N03 = (massJ510N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ513N03 := (xs504.drop 9 |>.take 3)
noncomputable def massJ513N03 : Nat :=
  ((itemJ513N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11870)) 0)
theorem okJ513N03 : paired cooling H K 11870 itemJ513N03 = (massJ513N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ516N03 := (xs516.drop 0 |>.take 3)
noncomputable def massJ516N03 : Nat :=
  ((itemJ516N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11873)) 0)
theorem okJ516N03 : paired cooling H K 11873 itemJ516N03 = (massJ516N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ519N03 := (xs516.drop 3 |>.take 3)
noncomputable def massJ519N03 : Nat :=
  ((itemJ519N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11875)) 0)
theorem okJ519N03 : paired cooling H K 11875 itemJ519N03 = (massJ519N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ522N03 := (xs516.drop 6 |>.take 3)
noncomputable def massJ522N03 : Nat :=
  ((itemJ522N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11877)) 0)
theorem okJ522N03 : paired cooling H K 11877 itemJ522N03 = (massJ522N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ525N03 := (xs516.drop 9 |>.take 3)
noncomputable def massJ525N03 : Nat :=
  ((itemJ525N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 11878)) 0)
theorem okJ525N03 : paired cooling H K 11878 itemJ525N03 = (massJ525N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
