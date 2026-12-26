/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingMultiplier
public import WitsBenchmark.V14SavingPureBase

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

set_option exponentiation.threshold 2048

theorem exponent_equal (a b c : ℕ) : Pure.exponent64 a b c = exponent64 a b c := by
  induction b generalizing c with
  | zero => rfl
  | succ b ih =>
    rw [Pure.exponent64,exponent64,ih]

theorem rounding_equal (x : ℤ) (d : ℕ) : Pure.round64 x d = round64 x d := by
  simp only [Pure.round64,round64,Pure.spacing64,spacing64,exponent_equal,Pure.tie64,tie64]; ring

theorem add_equal (x y : ℤ) : Pure.add64 x y = add64 x y := rounding_equal _ _
theorem times_equal (x y : ℤ) : Pure.mul64 x y = mul64 x y := rounding_equal _ _
theorem one_equal : Pure.one64 = one64 := rfl
theorem literal_equal : Pure.literal025 = literal025 := rounding_equal _ _

theorem steps_equal (j : ℕ) (x : ℤ) : Pure.repeat64 j x = repeat64 j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Pure.repeat64,repeat64,ih,times_equal]

theorem stage_equal (x : ℤ) (j : ℕ) : Pure.eeStage x j = eeStage x j := by
  induction j with
  | zero => simp only [Pure.eeStage,eeStage,add_equal,one_equal]
  | succ j ih =>
    simp only [Pure.eeStage,eeStage,ih,add_equal,times_equal,rounding_equal]

theorem input_equal (m j : ℕ) : Pure.feeInput m j = feeInput m j := by
  simp only [Pure.feeInput,feeInput,times_equal,add_equal,rounding_equal,literal_equal,one_equal]

theorem from_pure {m j : ℕ} (h : Pure.valid m j) : validFee m j := by
  simp only [Pure.valid,Pure.codeOK,Pure.feeCode,Pure.applyEE,input_equal,one_equal,
    steps_equal,stage_equal,rounding_equal] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  exact ⟨abs_lt.mpr ⟨h₁,h₂⟩,h₃⟩

end Wits.Gaussian.V14.Saving
