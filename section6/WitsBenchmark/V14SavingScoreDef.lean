/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureDots

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

def tangency (w j i m : Nat) : Prop :=
  i ≤ 320 ∧ (i = 0 ∨ uz w i ≤ uz w (i-1)+40000*(j+1)) ∧
  (i = 320 ∨ uz w i + 40000*(j+1) ≤ uz w (i+1)) ∧ 40000*(j+1)*i ≤ uz w i+m

instance (w j i m : Nat) : Decidable (tangency w j i m) := by unfold tangency;infer_instance

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
