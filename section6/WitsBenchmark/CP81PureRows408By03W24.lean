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

def itemJ408N03 := (xs408.drop 0 |>.take 3)
noncomputable def massJ408N03 : Nat :=
  ((itemJ408N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9752)) 0)
theorem okJ408N03 : paired cooling H K 9752 itemJ408N03 = (massJ408N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ411N03 := (xs408.drop 3 |>.take 3)
noncomputable def massJ411N03 : Nat :=
  ((itemJ411N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9755)) 0)
theorem okJ411N03 : paired cooling H K 9755 itemJ411N03 = (massJ411N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ414N03 := (xs408.drop 6 |>.take 3)
noncomputable def massJ414N03 : Nat :=
  ((itemJ414N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9758)) 0)
theorem okJ414N03 : paired cooling H K 9758 itemJ414N03 = (massJ414N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ417N03 := (xs408.drop 9 |>.take 3)
noncomputable def massJ417N03 : Nat :=
  ((itemJ417N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9761)) 0)
theorem okJ417N03 : paired cooling H K 9761 itemJ417N03 = (massJ417N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ420N03 := (xs420.drop 0 |>.take 3)
noncomputable def massJ420N03 : Nat :=
  ((itemJ420N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9764)) 0)
theorem okJ420N03 : paired cooling H K 9764 itemJ420N03 = (massJ420N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ423N03 := (xs420.drop 3 |>.take 3)
noncomputable def massJ423N03 : Nat :=
  ((itemJ423N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9766)) 0)
theorem okJ423N03 : paired cooling H K 9766 itemJ423N03 = (massJ423N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ426N03 := (xs420.drop 6 |>.take 3)
noncomputable def massJ426N03 : Nat :=
  ((itemJ426N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9767)) 0)
theorem okJ426N03 : paired cooling H K 9767 itemJ426N03 = (massJ426N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ429N03 := (xs420.drop 9 |>.take 3)
noncomputable def massJ429N03 : Nat :=
  ((itemJ429N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 9768)) 0)
theorem okJ429N03 : paired cooling H K 9768 itemJ429N03 = (massJ429N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
