/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardData_M

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

def timesQ (u v : Nat) := u*v/Q
def squareN (i : Nat) : Nat :=
  match i with
  | 0 => atom
  | j+1 => timesQ (squareN j) (squareN j)
def slot (j i : Nat) := digit (256*j+i)
def digitOK (j i : Nat) : Bool :=
  if i=0 then decide (slot j i=Q)
  else decide (slot j i=timesQ (slot j (i-1)) (slot j 1))
theorem rolls : ∀ i : Fin 4, slot i 1 = squareN (8*i.val) := by decide +kernel
theorem recurs : ∀ j : Fin 4, inspectAll (digitOK j) 256 = true := by decide +kernel

theorem init_digit (j : Nat) (hj : j < 4) : slot j 0 = Q := by
  have h := inspect_spec _ (recurs ⟨j,hj⟩) (show 0<256 by decide)
  simpa only [digitOK,if_true,decide_eq_true_eq] using h

theorem digit_step (j i : Nat) (hj : j < 4) (hi : i+1<256) :
    slot j (i+1)=timesQ (slot j i) (squareN (8*j)) := by
  have h := inspect_spec _ (recurs ⟨j,hj⟩) hi
  have e : slot j 1 = squareN (8*j) := rolls ⟨j,hj⟩
  simpa only [digitOK,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,decide_eq_true_eq,e] using h

def partialE (n : Nat) : Nat :=
  timesQ (timesQ (slot 0 (n%256)) (slot 1 (n/256%256)))
    (timesQ (slot 2 (n/65536%256)) (slot 3 (n/16777216)))
def loE (n : Nat) := if n < 4294967296 then partialE n else 0
def hiE (n : Nat) := if n < 4294967296 then partialE n + error else Q

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
