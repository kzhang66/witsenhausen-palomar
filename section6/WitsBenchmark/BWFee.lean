/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee0
public import WitsBenchmark.V14CP47Fee

@[expose] public section

/-! the sums and the odds test of the namespace `CutBills` -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Fee
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial
open Wits.Gaussian.V14.Outer.Gap (ar unit)
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open BW BW.Debit BW.Verify
noncomputable section
theorem sumF_eq (z b l u : Nat) : sumF z b l u = CutBills.sumFee z b l u := by
  unfold sumF; rw [fee_eq,cnt_eq]; rfl
theorem cert_ok {i l z : Nat} (h : cert i l z = true) : CutBills.Numeric.Certified i l z := by
  unfold cert at h; rw [fr_eq,hM_eq,ml_eq,hH_eq,ml_eq,fal_eq,ml_eq,ble_iff] at h; exact h
end
end BW.Fee
