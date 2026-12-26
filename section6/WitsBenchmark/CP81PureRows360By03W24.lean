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

def itemJ360N03 := (xs360.drop 0 |>.take 3)
noncomputable def massJ360N03 : Nat :=
  ((itemJ360N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8797)) 0)
theorem okJ360N03 : paired cooling H K 8797 itemJ360N03 = (massJ360N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ363N03 := (xs360.drop 3 |>.take 3)
noncomputable def massJ363N03 : Nat :=
  ((itemJ363N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8800)) 0)
theorem okJ363N03 : paired cooling H K 8800 itemJ363N03 = (massJ363N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ366N03 := (xs360.drop 6 |>.take 3)
noncomputable def massJ366N03 : Nat :=
  ((itemJ366N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8803)) 0)
theorem okJ366N03 : paired cooling H K 8803 itemJ366N03 = (massJ366N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ369N03 := (xs360.drop 9 |>.take 3)
noncomputable def massJ369N03 : Nat :=
  ((itemJ369N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8806)) 0)
theorem okJ369N03 : paired cooling H K 8806 itemJ369N03 = (massJ369N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ372N03 := (xs372.drop 0 |>.take 3)
noncomputable def massJ372N03 : Nat :=
  ((itemJ372N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8808)) 0)
theorem okJ372N03 : paired cooling H K 8808 itemJ372N03 = (massJ372N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ375N03 := (xs372.drop 3 |>.take 3)
noncomputable def massJ375N03 : Nat :=
  ((itemJ375N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8810)) 0)
theorem okJ375N03 : paired cooling H K 8810 itemJ375N03 = (massJ375N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ378N03 := (xs372.drop 6 |>.take 3)
noncomputable def massJ378N03 : Nat :=
  ((itemJ378N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8812)) 0)
theorem okJ378N03 : paired cooling H K 8812 itemJ378N03 = (massJ378N03,true) := by
  rw [← HM_eq]; decide +kernel

def itemJ381N03 := (xs372.drop 9 |>.take 3)
noncomputable def massJ381N03 : Nat :=
  ((itemJ381N03.map Prod.fst).foldl (fun v p =>
    v + slide7 (rawPulse cooling p * tag7 p) (anchor7 p - 8812)) 0)
theorem okJ381N03 : paired cooling H K 8812 itemJ381N03 = (massJ381N03,true) := by
  rw [← HM_eq]; decide +kernel

end Wits.Gaussian.V14.Phase.Light.Packed
