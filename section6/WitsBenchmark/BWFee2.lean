/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee
public import WitsBenchmark.V14CP60Rect

@[expose] public section

/-! `fee_decide [defs]`: unfolds the listed predicates, replaces the sums and the odds test by their fast equal forms, decides the rest. -/
set_option autoImplicit false
namespace BW.Fee
open Wits.Gaussian.V14.Outer.Gap (ar unit)
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open BW BW.Debit BW.Verify
noncomputable section
def tlF (z d l : Nat) : Nat := force d fun d => force (raw% (l-468)/25) fun x => sm2 z x (fun t => inl% (d*(d-20*t)+99)/100) (raw% (l-1800)/10)
theorem tlF_eq (z d l : Nat) : tlF z d l = CutBills.Fine.tally z d l := by
  unfold tlF; rw [fe,fe,sm2_eq]; rfl
end
theorem cert_iff (i l z : Nat) : CutBills.Numeric.Certified i l z ↔ cert i l z = true := by
  refine ⟨fun h => ?_,cert_ok⟩
  unfold cert; rw [fr_eq,hM_eq,ml_eq,hH_eq,ml_eq,fal_eq,ml_eq,ble_iff]; exact h
theorem tl_swap (z d l : Nat) : CutBills.Fine.tally z d l = tlF z d l := (tlF_eq z d l).symm
theorem sum_swap (z b l u : Nat) : CutBills.sumFee z b l u = sumF z b l u := (sumF_eq z b l u).symm
syntax "fee_decide" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| fee_decide [$xs,*]) => `(tactic| (
      set_option simprocs false in simp (config := {decide := false, failIfUnchanged := false}) only [$xs,*]
      set_option simprocs false in simp (config := {decide := false, failIfUnchanged := false}) only [cert_iff,tl_swap,sum_swap]
      set_option synthInstance.maxHeartbeats 0 in set_option synthInstance.maxSize 1000000 in decide +kernel))
end BW.Fee
