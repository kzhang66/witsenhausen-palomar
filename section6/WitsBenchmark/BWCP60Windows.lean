/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee2
public import WitsBenchmark.V14CP60Rect

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
open Parameters Local Local.Low Trace Packet Central Saving.Near
set_option maxHeartbeats 120000000
set_option maxRecDepth 64000
set_option Elab.async false
variable {b z l : ℕ} {x : ℝ}

def Run (b z : ℕ) : ℕ → List ℕ → Prop
  | l, [] => 4950 ≤ l
  | l, h::hs => l ≤ h ∧ Good b z l h ∧ Run b z h hs
instance (b z l : ℕ) (hs : List ℕ) : Decidable (Run b z l hs) := by
  induction hs generalizing l with
  | nil => rw [Run];infer_instance
  | cons h hs ih =>
    haveI := ih h
    rw [Run]
    infer_instance

theorem locate {hs : List ℕ} (hw : Run b z l hs) (hl : 4025 ≤ l) (hx : (l:ℝ)/1000 ≤ x)
    (hu : x < 4.95) :
    ∃ i j, 4025 ≤ i ∧ Good b z i j ∧ x ∈ Icc ((i:ℝ)/1000) ((j:ℝ)/1000) := by
  induction hs generalizing l with
  | nil =>
    rw [Run] at hw
    have h : (4950:ℝ) ≤ l := by exact_mod_cast hw
    linarith only [h,hx,hu]
  | cons h hs ih =>
    rw [Run] at hw
    rcases le_total x ((h:ℝ)/1000) with h₁|h₁
    · exact ⟨l,h,hl,hw.2.1,hx,h₁⟩
    exact ih hw.2.2 (hl.trans hw.1) h₁

def Windows (b z : ℕ) (hs : List ℕ) : Prop :=
  width b < origin 7 ∧ 0 < z ∧
  Numeric.Certified (25*(origin 7-width b)) (25*(origin 7+103)) z ∧ Run b z 4025 hs
instance (b z : ℕ) (hs : List ℕ) : Decidable (Windows b z hs) := by
  unfold Windows
  infer_instance
theorem win5 : Windows 5 10710 [4285, 4470, 4600, 4690, 4760, 4810, 4850, 4880, 4900, 4915, 4930, 4940, 4950] := by fee_decide [Windows,Run,Good]
theorem win7 : Windows 7 15856 [4385, 4640, 4815, 4945, 4950] := by fee_decide [Windows,Run,Good]
theorem win10 : Windows 10 24233 [4465, 4765, 4950] := by fee_decide [Windows,Run,Good]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
