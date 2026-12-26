/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main96Index

@[expose] public section

namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- A smaller central gap range only changes a contiguous prefix of the
original row ordering. The old keys outside that prefix are unchanged. -/
def rows106 (n i m j : Nat) :=
  (old96 i m j ∧ test96 i m j) ∧ (i < n → 866 ≤ j ∧ j ≤ 1682)

def size106 (n : Nat) := 29694758 - 245*n


variable {n i m j : Nat}








theorem counts106 : size106 492 = 29574218 ∧ size106 516 = 29568338 := by decide

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
