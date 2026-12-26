/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterFine

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 480000000
set_option maxRecDepth 32000
set_option Elab.async false

/-- Geometric data needed for the refined test. No preliminary price
    inequality is required. -/
def Guarded (l A q L v : Nat) : Prop :=
  (0 < loE (jump (A-L) (A+q)+1) ∧ 0 < loE (jump A (A+q)+1)) ∧
  q % 5 = 0 ∧
  (v < 18000 ∧ v ≥ q ∧ 25 < q ∧ q ≤ 5750 ∧ L < A ∧ 0 < l ∧ 0 < A ∧ 0 < L)

instance (l A q L v : Nat) : Decidable (Guarded l A q L v) := by
  unfold Guarded; infer_instance

theorem guarded_of_checked {l A q L v t m n : Nat} (hc : Checked l A q L v t m n) :
    Guarded l A q L v := ⟨hc.1, hc.2.1.1, hc.2.2.1⟩

def shortL (s : Nat) : Nat := if s = 1 then 2700 else 3650
def shortXi (s : Nat) : Nat := if s = 1 then 250 else 150

def shortWin (i j s : Nat) : Nat × Nat :=
  if j ≠ 0 then (0,0) else
  if s = 1 then if i < 9 then (20,25) else (5,15)
  else if i < 8 then (5,15) else (0,0)

def shortTest (i j s : Nat) :=
  let l := start i
  let v := trial i j - shortXi s
  let q := level j
  Guarded l (l+250) q (shortL s) v ∧
    refined l (l+250) q (shortL s) v (high j)
      (choice i j - (shortWin i j s).1) (choice i j + (shortWin i j s).2)

instance (i j s : Nat) : Decidable (shortTest i j s) := by unfold shortTest; infer_instance

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
