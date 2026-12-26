/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee
public import WitsBenchmark.V14CP50Front

@[expose] public section

/-! `score_decide [defs]`: unfolds the listed predicates, replaces the sums and the odds test by their fast equal forms, decides the rest. -/
set_option autoImplicit false
namespace BW.Fee
open Wits.Gaussian.V14.Outer.Gap (ar unit)
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open BW BW.Debit BW.Verify
noncomputable section
def scF (z l : Nat) : Nat := force (raw% 5*(l-10+12)) fun q => force (raw% l-57) fun x => sm2 z x (fun t => inl% (q*(q-4*t)+3)/4) (cnt l)
theorem scF_eq (z l : Nat) : scF z l = CP50Dense.score z l := by
  unfold scF; rw [fe,fe,sm2_eq,cnt_eq]; rfl
end
theorem cert_iff0 (i l z : Nat) : CutBills.Numeric.Certified i l z ↔ cert i l z = true := by
  refine ⟨fun h => ?_,cert_ok⟩
  unfold cert; rw [fr_eq,hM_eq,ml_eq,hH_eq,ml_eq,fal_eq,ml_eq,ble_iff]; exact h
theorem sc_swap0 (z l : Nat) : CP50Dense.score z l = scF z l := (scF_eq z l).symm
theorem sum_swap0 (z b l u : Nat) : CutBills.sumFee z b l u = sumF z b l u := (sumF_eq z b l u).symm
syntax "score_decide" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| score_decide [$xs,*]) => `(tactic| (
      set_option simprocs false in simp (config := {decide := false, failIfUnchanged := false}) only [$xs,*]
      set_option simprocs false in simp (config := {decide := false, failIfUnchanged := false}) only [cert_iff0,sc_swap0,sum_swap0]
      decide +kernel))
end BW.Fee
