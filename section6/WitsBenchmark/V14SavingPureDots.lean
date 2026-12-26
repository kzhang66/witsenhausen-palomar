/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureDot_M
public import WitsBenchmark.V14SavingPureAssess

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

instance (a b : Nat) : Decidable (clipped a b) := by unfold clipped;infer_instance

def WellFormed (x u v : Nat) : Prop :=
  clipped u 320 ∧ clipped v 320 ∧
  inspectAll (fun i => decide (column u i = leftFee (x+i) ∧ column v i = rightFee (x+i) ∧
    column u i < wlim ∧ column v i < wlim)) 320 = true

instance (x u v : Nat) : Decidable (WellFormed x u v) := by unfold WellFormed;infer_instance

def uz (w i : Nat) := column w (320-i)

def ceiling (d k i r : Nat) : Prop :=
  10000000*(k+1)+25000*((d-2*i)^2+(2*i-d)^2) ≤ r+25000*(d+320-2*i)^2
instance (d k i r : Nat) : Decidable (ceiling d k i r) := by unfold ceiling;infer_instance

def ConvexRow (d k w : Nat) : Prop :=
  inspectAll (fun i => decide (uz w i < ulim ∧ ceiling d k i (uz w i) ∧
    (i+2 ≤ 320 → 2*uz w (i+1) ≤ uz w i + uz w (i+2)))) 321 = true
instance (d k w : Nat) : Decidable (ConvexRow d k w) := by unfold ConvexRow;infer_instance

def paidUp (x k p u v w : Nat) :=
  (finalSum u v w + residue x k)*scale ≤ p * 1000000000 * qLow x
instance (x k p u v w : Nat) : Decidable (paidUp x k p u v w) := by unfold paidUp;infer_instance

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
