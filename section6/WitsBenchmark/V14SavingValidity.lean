/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPayment
public import WitsBenchmark.V14SavingPureAgree
public import WitsBenchmark.V14SavingFeeSound
public import WitsBenchmark.V14SavingRawBridge

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price

set_option exponentiation.threshold 2048

theorem scale_link (w : ℕ) :
    asReal (((w*(2^1012:ℕ)):ℕ):ℤ) = asDyadic w := by
  unfold asReal asDyadic one64
  push_cast
  ring

theorem selected_valid (n : ℕ) (h : Sound n) :
    asDyadic (L n) = asReal (feeCode (gap (row n)) (choice n)) ∧
    1/16 < asDyadic (L n) ∧ asDyadic (L n) < 1 ∧
    exp (-2.74*((choice n:ℝ)/40)) < asDyadic (L n) := by
  obtain ⟨ht,ht',hg,hg',_,_,_,_,_,⟨hl,_⟩,_⟩ := h
  have hh := all_lines (gap (row n)-53) (choice n-18) (by omega) (by omega)
  unfold Valid at hh
  dsimp only at hh
  rw [Nat.sub_add_cancel hg,Nat.sub_add_cancel ht] at hh
  obtain ⟨he,hc⟩ := hh.resolve_left (Nat.ne_of_gt hl)
  simp only [Pure.feeCode,Pure.applyEE,input_equal,steps_equal,stage_equal,rounding_equal] at he
  have he' : feeCode (gap (row n)) (choice n) = ((L n * (2^1012:ℕ):ℕ):ℤ) := he
  have hc' : codeOK ((L n * (2^1012:ℕ):ℕ):ℤ) (choice n) := by
    simp only [Pure.codeOK,one_equal] at hc
    exact hc
  have hv := fee_sound hc'
  rw [scale_link] at hv
  exact ⟨by rw [he',scale_link],hv⟩

end Hard.Price
end Wits.Gaussian.V14.Saving
