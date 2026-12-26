/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleQuotient
public import WitsBenchmark.PracRuleDecay_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {z : ℂ} {k : ℤ} {m : ℝ}

theorem real_disk (ht : |t| ≤ 2) (hw : z ∈ Metric.closedBall ((k:ℂ)+(t:ℂ)) 24) :
    |(k:ℝ)| ≤ |z.re|+26 := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hw
  have hh := (Complex.abs_re_le_norm _).trans hw
  simp only [Complex.sub_re,Complex.add_re,Complex.intCast_re,Complex.ofReal_re] at hh
  rw [abs_le] at hh ht ⊢
  constructor <;> linarith [neg_le_abs z.re,le_abs_self z.re]

theorem strip_exp (hr : |(k:ℝ)| ≤ |z.re|+26) (hi : |z.im| ≤ 24) (hu : |u| ≤ 65) :
    (-(z/1040)^2/2 + phasor u z).re ≤ 1 + -|(k:ℝ)|/104000 := by
  have he : (-(z/1040)^2/2+phasor u z).re =
      -(z.re/1040-u)^2/2+(z.im/1040)^2/2 := by
    simp [phasor,Complex.div_re,pow_two,Complex.div_im]
    ring
  rw [he]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hh
  rcases le_total 0 z.re with hx|hx
  · rw [abs_of_nonneg hx] at hr
    linarith only [sq_nonneg (z.re/1040-u-1/100),hr,hh,(abs_le.mp hu).2]
  rw [abs_of_nonpos hx] at hr
  linarith only [sq_nonneg (z.re/1040-u+1/100),hr,hh,(abs_le.mp hu).1]

theorem unit_exp : exp 1 ≤ 3 := by
  have he := exp_est.1
  rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add] at he
  nlinarith only [he]

theorem product_wave (m u : ℝ) (z : ℂ) : common z * wave m u z =
    (m:ℂ)*(unitFactor:ℂ)/1040*Complex.exp (-(z/1040)^2/2+phasor u z) := by
  rw [common,wave,Complex.exp_add]
  ring

theorem strip_wave (hm : 0 ≤ m) (hu : |u| ≤ 65) (ht : |t| ≤ 2)
    (hw : z ∈ Metric.closedBall ((k:ℂ)+(t:ℂ)) 24) :
    ‖common z‖*‖wave m u z‖ ≤ m*(3/1040*envBand k) := by
  have hi : |z.im| ≤ 24 := imag_disk (t:=k+t) (by
    rw [Complex.ofReal_add,Complex.ofReal_intCast];exact hw)
  have he := Real.exp_le_exp.mpr (strip_exp (real_disk ht hw) hi hu)
  rw [Real.exp_add] at he
  have hh := he.trans (mul_le_mul_of_nonneg_right unit_exp (Real.exp_pos _).le)
  have hf := precise_constant.1.trans precise_constant.2.1
  rw [← norm_mul,product_wave,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf,Complex.norm_exp,
    show ‖(1040:ℂ)‖=(1040:ℝ) by norm_num]
  have hc : m*unitFactor/1040 ≤ m/1040 := by
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hm
      (Local.Low.GridBound.unit_upper.trans (by norm_num))) (by norm_num)
  exact (mul_le_mul hc hh (Real.exp_pos _).le (by positivity)).trans_eq (by unfold envBand;ring)

end Wits.Gaussian.Reference.Rule
