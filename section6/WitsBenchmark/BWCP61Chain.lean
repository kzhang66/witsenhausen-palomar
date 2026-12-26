/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee2
public import WitsBenchmark.V14CP61Credit

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit
open Parameters Local Local.Low Trace Packet Central Saving.Near
set_option maxHeartbeats 120000000
set_option maxRecDepth 64000
set_option Elab.async false
variable {b z Q K C D l A J : ℕ} {x : ℝ}

def Chain (b z Q K C D : ℕ) : ℕ → List ℕ → Prop
  | l, [] => D ≤ l
  | l, h::hs => Test b z Q K C l h ∧ Chain b z Q K C D h hs
instance (b z Q K C D l : ℕ) (hs : List ℕ) : Decidable (Chain b z Q K C D l hs) := by
  induction hs generalizing l with
  | nil => rw [Chain];infer_instance
  | cons h hs ih =>
    haveI := ih h
    rw [Chain]
    infer_instance

theorem find {hs : List ℕ} (hw : Chain b z Q K C D l hs) (hx : (l:ℝ)/1000 ≤ x)
    (hu : x < (D:ℝ)/1000) :
    ∃ i j, Test b z Q K C i j ∧ x ∈ Icc ((i:ℝ)/1000) ((j:ℝ)/1000) := by
  induction hs generalizing l with
  | nil =>
    rw [Chain] at hw
    have h : (D:ℝ) ≤ l := by exact_mod_cast hw
    linarith only [h,hx,hu]
  | cons h hs ih =>
    rw [Chain] at hw
    rcases le_total x ((h:ℝ)/1000) with h₁|h₁
    · exact ⟨l,h,hw.1,hx,h₁⟩
    exact ih hw.2 h₁

def Proof (A J b z Q K C D : ℕ) (hs : List ℕ) : Prop :=
  width b < origin A ∧ 0 < z ∧
  Numeric.Certified (25*(origin A-width b)) (25*(origin A+J)) z ∧
  Q ≤ D ∧ Q^2+25000*C ≤ (D-Q)^2+25000*270 ∧ Chain b z Q K C D 4025 hs
instance (A J b z Q K C D : ℕ) (hs : List ℕ) : Decidable (Proof A J b z Q K C D hs) := by
  unfold Proof
  infer_instance
theorem sweep0x5 : Proof 0 104 5 7966 2625 473 170 4721 [4274, 4461, 4602, 4711, 4721] := by fee_decide [Proof,Chain,Test]
theorem sweep0x7 : Proof 0 104 7 11294 2625 473 170 4721 [4369, 4622, 4721] := by fee_decide [Proof,Chain,Test]
theorem sweep0x10 : Proof 0 104 10 16389 2625 473 170 4721 [4436, 4721] := by fee_decide [Proof,Chain,Test]
theorem sweep7x5 : Proof 7 104 5 10897 2625 473 220 5000 [4305, 4504, 4644, 4745, 4820, 4877, 4921, 4955, 4983, 5000] := by fee_decide [Proof,Chain,Test]
theorem sweep7x7 : Proof 7 104 7 16124 2625 473 220 5000 [4408, 4674, 4861, 4999, 5000] := by fee_decide [Proof,Chain,Test]
theorem sweep7x10 : Proof 7 104 10 24635 2625 473 220 5000 [4485, 4798, 5000] := by fee_decide [Proof,Chain,Test]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit
