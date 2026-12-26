/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main133Dense_T

@[expose] public section

namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 40000
set_option Elab.async false

def kept143 (i m j : Nat) : Prop :=
  kept133 i m j ∧ (5*i+m < 4973 → 456 ≤ j) ∧ 200 ≤ j

def trim143 (u : Nat) :=
  if u < 4053 then 0 else if u < 4363 then 456 else if u < 4973 then 455
  else if u < 6200 then 199 else 0

def shift143 (u : Nat) :=
  456*min (u-4053) 310 + 455*min (u-4363) 610 + 199*min (u-4973) 1227



theorem inc143 (u : Nat) : shift143 (u+1) = shift143 u + trim143 u := by
  unfold shift143 trim143
  split
  · omega
  split
  · omega
  split
  · omega
  split <;> omega


















end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
