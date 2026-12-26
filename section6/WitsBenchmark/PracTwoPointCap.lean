/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTwoMass_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

open Real (log)
theorem two_point (hw : w ∈ Icc (0:ℝ) 1) (x : ℝ) : log (moment w x) ≤ w*x+x^2/8 := by
  rcases le_total 0 x with h|h
  · exact two_point_pos hw h
  have hu : 1-w ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hw.2,sub_le_self _ hw.1⟩
  have he : moment w x = exp x*moment (1-w) (-x) := by
    rw [moment,moment,Real.exp_neg];field_simp;ring
  rw [he,Real.log_mul (Real.exp_pos _).ne' (moment_pos hu _).ne',Real.log_exp]
  linarith only [two_point_pos hu (neg_nonneg.mpr h)]

theorem arithmetic_log (hx : 0 < x) (hy : 0 < y) (hw : w ∈ Icc (0:ℝ) 1) :
    log ((1-w)*x+w*y) ≤ (1-w)*log x+w*log y+(log y-log x)^2/8 := by
  have he : (1-w)*x+w*y = x*moment w (log y-log x) := by
    rw [moment,Real.exp_sub,Real.exp_log hx,Real.exp_log hy]
    field_simp
  rw [he,Real.log_mul hx.ne' (moment_pos hw _).ne']
  linarith only [two_point hw (log y-log x)]

theorem tilted_discount (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : w ∈ Icc (0:ℝ) 1) (hd : |log y-log x| ≤ d)
    (hu : (1-w)*log x+w*log y ≤ log z) :
    (1-d^2/8)*((1-w)*x+w*y) ≤ z := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at h1
  have h2 : 0 < (1-w)*x+w*y := by
    rcases hw.1.eq_or_lt with h|h
    · rw [← h];simpa using hx
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw.2) hx.le) (mul_pos h hy)
  have h3 := Real.add_one_le_exp (-(d^2/8))
  have h4 : log ((1-w)*x+w*y) + -(d^2/8) ≤ log z := by
    linarith only [arithmetic_log hx hy hw,hu,h1]
  have h5 := Real.exp_le_exp.mpr h4
  rw [Real.exp_add,Real.exp_log h2,Real.exp_log hz] at h5
  linarith only [h5,mul_le_mul_of_nonneg_left h3 h2.le]

end Wits.Gaussian.Local.Charge
