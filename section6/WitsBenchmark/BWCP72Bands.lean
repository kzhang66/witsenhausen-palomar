/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWCP67Outer

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

def Box (z B K V l h : ℕ) : Prop :=
  K+3132 ≤ l ∧ 10000*V*unit ≤ (l-K)^2*tally z (h+B) (l-K+468)

instance (z B K V l h : ℕ) : Decidable (Box z B K V l h) := by
  unfold Box
  infer_instance

def Chain (z B K V D : ℕ) : ℕ → List ℕ → Prop
  | l, [] => D < l
  | l, h::hs => Box z B K V l h ∧ Chain z B K V D h hs

instance (z B K V D l : ℕ) (hs : List ℕ) :
    Decidable (Chain z B K V D l hs) := by
  induction hs generalizing l with
  | nil => rw [Chain];infer_instance
  | cons h hs ih =>
    haveI := ih h
    rw [Chain]
    infer_instance

theorem cover {x : ℝ} {hs : List ℕ} (hw : Chain z B K V D l hs)
    (hx : (l:ℝ)/1000 ≤ x) (hu : x ≤ (D:ℝ)/1000) :
    ∃ i j, Box z B K V i j ∧ x ∈ Icc ((i:ℝ)/1000) ((j:ℝ)/1000) := by
  induction hs generalizing l with
  | nil =>
    rw [Chain] at hw
    have h : (D:ℝ) < l := by exact_mod_cast hw
    linarith only [h,hx,hu]
  | cons h hs ih =>
    rw [Chain] at hw
    rcases le_total x ((h:ℝ)/1000) with h₁|h₁
    · exact ⟨l,h,hw.1,hx,h₁⟩
    exact ih hw.2 h₁

set_option maxHeartbeats 150000000


def Panel (A J K V D z w B : ℕ) (xs : List ℕ) : Prop :=
  width 5 < origin A ∧ 0 < z ∧ w ≤ z ∧ (z-w)*25*5 ≤ z*B ∧
  Numeric.Certified (25*(origin A-width 5)) (25*(origin A+J)) z ∧
  Numeric.Certified (25*(origin A-0)) (25*(origin A+J)) w ∧
  468 ≤ K ∧ Chain z B K V D 4110 xs

instance (A J K V D z w B : ℕ) (xs : List ℕ) : Decidable (Panel A J K V D z w B xs) := by
  unfold Panel
  infer_instance
theorem band700 : Panel 34 118 700 32 5400 49380 11065 97 [4948, 5297, 5402] := by fee_decide [Panel,Chain,Box]
theorem band740 : Panel 34 140 740 32 5600 82155 18915 97 [5081, 5476, 5592, 5610] := by fee_decide [Panel,Chain,Box]
theorem band756 : Panel 34 148 756 32 5680 99064 22965 97 [5127, 5539, 5657, 5685] := by fee_decide [Panel,Chain,Box]
theorem band762 : Panel 34 151 762 32 5710 106299 24698 96 [5146, 5563, 5683, 5713] := by fee_decide [Panel,Chain,Box]
theorem band900 : Panel 34 148 900 32 5600 99064 22965 97 [5042, 5465, 5596, 5620] := by fee_decide [Panel,Chain,Box]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
