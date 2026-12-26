/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHShare
public import WitsBenchmark.V14SavingScoreDef
public import WitsBenchmark.V14SavingPureAngles
public import WitsBenchmark.V14SavingPurePolyData

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 200000000
set_option maxRecDepth 20000
set_option Elab.async false

def fineCheck (d k j m : Nat) : Prop :=
  (j < 194 → m*10^9 ≤ 10*(34-k)*cosLo j+2*d*sinLo j+4000000000000*j*j) ∧
  (194 ≤ j → m+10000000*(k+1)+1 ≤ 4000*j*(5*d+j)+credit k j)

instance (d k j m : Nat) : Decidable (fineCheck d k j m) := by
  unfold fineCheck
  infer_instance

def burden (w i j : Nat) := 40000*(j+1)*i - uz w i
def priceOK (r j i : Nat) :=
   let m := burden (curve r) i j
   tangency (curve r) j i m ∧ fineCheck (102+r/3) (22+r%3) j m
instance (r j i : Nat) : Decidable (priceOK r j i) := by unfold priceOK;infer_instance

def pivot (p j : Nat) := (p >>> (9*j))%512
def sale (r p : Nat) :=
  inspectAll (fun j => decide (priceOK r j (pivot p j))) 800 = true
instance (r p : Nat) : Decidable (sale r p) := by unfold sale;infer_instance

def sold (r : Nat) := ∃ p, sale r p

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
