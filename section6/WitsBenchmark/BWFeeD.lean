/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee
public import WitsBenchmark.V14CP52Dual

@[expose] public section

/-! `Dual` (families CP53, CP55) from the raw test. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace BW.Fee
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial
open Wits.Gaussian.V14.Outer.Gap (ar unit)
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open BW BW.Debit BW.Verify
noncomputable section
def dualT (a x b t l u h z n K : Nat) : Bool := force (CutBills.width b) fun w => both (both (Nat.ble (Nat.succ w) (org a)) (both (Nat.ble 1 z) (Nat.ble 1 n)))
  (both (cert (raw% 25*(org a-w)) (raw% 25*(org a+x)) z)
    (Nat.ble (raw% (n*t*t+250000)*U) (raw% 625*((n*Nat.pow (l-h) 2+400*(n-1)*K)*U+Nat.pow (5*l-(h+1)) 2*sumF (n*z) b l u))))
theorem dual_of {a x b t l u h z n K : Nat} (h' : dualT a x b t l u h z n K = true) : CutBills.Dual a x b t l u h z n K := by
  unfold dualT at h'
  rw [fe,sumF_eq] at h'
  simp only [both_iff,ble_iff] at h'
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ := h'
  rw [U_eq] at h₅
  exact ⟨h₁,h₂,h₃,cert_ok h₄,h₅⟩
end
end BW.Fee
