/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWCP72Bands
public import WitsBenchmark.V14CP65Interval

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Drift
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

variable {E : ℕ}

def Box (z E K V l h : ℕ) : Prop :=
  K ≤ l ∧ 4025 ≤ min l (l-K+E+468) ∧ h ≤ 5600 ∧
  z*E ≤ 1000*(l-K) ∧
  10000*V*unit ≤ (l-K+E)^2*tally z (h+90) (min l (l-K+E+468))

instance (z E K V l h : ℕ) : Decidable (Box z E K V l h) := by
  unfold Box
  infer_instance

def Chain (z E K V D : ℕ) : ℕ → List ℕ → Prop
  | l, [] => D < l
  | l, h::hs => Box z E K V l h ∧ Chain z E K V D h hs

instance (z E K V D l : ℕ) (hs : List ℕ) :
    Decidable (Chain z E K V D l hs) := by
  induction hs generalizing l with
  | nil => rw [Chain];infer_instance
  | cons h hs ih =>
    haveI := ih h
    rw [Chain]
    infer_instance

theorem cover {x : ℝ} {hs : List ℕ} (hw : Chain z E K V D l hs)
    (hx : (l:ℝ)/1000 ≤ x) (hu : x ≤ (D:ℝ)/1000) :
    ∃ i j, Box z E K V i j ∧ x ∈ Icc ((i:ℝ)/1000) ((j:ℝ)/1000) := by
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



def Panel (J K E z w : ℕ) (xs : List ℕ) : Prop :=
  0 < z ∧ w ≤ z ∧ (z-w)*25*5 ≤ z*90 ∧
  Numeric.Certified (25*(origin 12-width 5)) (25*(origin 12+J)) z ∧
  Numeric.Certified (25*(origin 12-0)) (25*(origin 12+J)) w ∧
  500 ≤ K ∧ E ≤ 150 ∧ Chain z E K 29 (4600+K) (4500+5*J) xs

instance (J K E z w : ℕ) (xs : List ℕ) : Decidable (Panel J K E z w xs) := by
  unfold Panel
  infer_instance
theorem reserve12 : Numeric.Certified (25*(origin 12-width 5)) (25*(origin 12+0)) 1000 :=
  by fee_decide [Panel,Chain,Box]
theorem interval109 : Panel 109 540 150 14905 4611 [5115, 5136, 5141] := by fee_decide [Panel,Chain,Box]
theorem interval120 : Panel 120 610 150 18222 5782 [5180, 5203, 5210, 5211] := by fee_decide [Panel,Chain,Box]
theorem interval122 : Panel 122 620 150 18902 6022 [5192, 5216, 5221] := by fee_decide [Panel,Chain,Box]
theorem interval124 : Panel 124 635 150 19607 6271 [5203, 5227, 5234, 5236] := by fee_decide [Panel,Chain,Box]
theorem interval127 : Panel 127 650 150 20717 6662 [5221, 5246, 5251] := by fee_decide [Panel,Chain,Box]
theorem interval130 : Panel 130 670 150 21891 7076 [5237, 5263, 5270, 5271] := by fee_decide [Panel,Chain,Box]
theorem interval134 : Panel 134 695 150 23563 7667 [5260, 5286, 5293, 5295, 5296] := by fee_decide [Panel,Chain,Box]
theorem interval139 : Panel 139 720 150 25841 8470 [5289, 5317, 5321] := by fee_decide [Panel,Chain,Box]
theorem interval144 : Panel 144 750 150 28347 9355 [5317, 5345, 5351] := by fee_decide [Panel,Chain,Box]
theorem interval150 : Panel 150 765 70 31690 10534 [5333, 5357, 5364, 5366] := by fee_decide [Panel,Chain,Box]
theorem interval153 : Panel 153 780 70 33513 11178 [5350, 5375, 5381] := by fee_decide [Panel,Chain,Box]
theorem interval156 : Panel 156 800 70 35445 11859 [5366, 5391, 5398, 5400, 5401] := by fee_decide [Panel,Chain,Box]
theorem interval160 : Panel 160 820 70 38204 12833 [5389, 5415, 5421] := by fee_decide [Panel,Chain,Box]
theorem interval164 : Panel 164 845 70 41187 13885 [5410, 5436, 5444, 5446] := by fee_decide [Panel,Chain,Box]
theorem interval169 : Panel 169 870 70 45261 15323 [5438, 5465, 5471] := by fee_decide [Panel,Chain,Box]
theorem interval174 : Panel 174 900 70 49759 16910 [5465, 5492, 5500, 5501] := by fee_decide [Panel,Chain,Box]
theorem interval180 : Panel 180 910 70 55782 19035 [5504, 5511] := by fee_decide [Panel,Chain,Box]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Drift
