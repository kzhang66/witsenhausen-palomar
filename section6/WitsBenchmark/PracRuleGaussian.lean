/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleRisk
public import WitsBenchmark.PracFarGrid_M
public import WitsBenchmark.PracHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Numbers

theorem exp_est : exp 2 ≤ 8 ∧ exp 10.4 ≤ 34000 := by
  have hu : expUpper 2 1 ≤ 8*unit := by decide +kernel
  have hv : expUpper 52 5 ≤ 34000*unit := by decide +kernel
  have hb := exp_upper 2 1 (by norm_num) (by norm_num)
  have hc := exp_upper 52 5 (by norm_num) (by norm_num)
  rw [show (↑(2:ℕ):ℝ)/↑(1:ℕ) = 2 by norm_num] at hb
  rw [show (↑(52:ℕ):ℝ)/↑(5:ℕ) = 10.4 by norm_num] at hc
  constructor
  · apply hb.trans
    rw [amount,div_le_iff₀ unit_r]
    exact_mod_cast hu
  apply hc.trans
  rw [amount,div_le_iff₀ unit_r]
  exact_mod_cast hv

def sourceC (z : ℂ) := (unitFactor:ℂ)/5*Complex.exp (-z^2/50)
def channelC (f : ℝ → ℝ) (z w : ℂ) := 0.04*(w-z)^2+riskC f w

theorem gaussian_norm {z : ℂ} (hz : |z.im| ≤ 22.75) : ‖sourceC z‖ ≤ 2720 := by
  have hn := Local.Low.GridBound.unit_upper
  have hp : 0 ≤ unitFactor := by unfold unitFactor;positivity
  have h1 : (-z^2/50).re ≤ 10.4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hh
    simp [pow_two,Complex.div_re]
    nlinarith [sq_nonneg z.re]
  have h2 := (Real.exp_le_exp.mpr h1).trans exp_est.2
  rw [sourceC,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,
    Complex.norm_exp,show ‖(5:ℂ)‖=(5:ℝ) by norm_num]
  exact (mul_le_mul (show unitFactor/5 ≤ (0.08:ℝ) by linarith) h2
    (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem channel_norm (hf : ∀ y, |f y| ≤ 65) {z w : ℂ}
    (hz : ‖z‖ ≤ 94) (hw : ‖w‖ ≤ 67) (hi : |w.im| ≤ 2) :
    ‖channelC f z w‖ ≤ 2*10^5 := by
  have ht : w.im^2/2 ≤ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hh
    linarith
  have h1 := (norm_risk hf w).trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (add_le_add hw (le_refl (65:ℝ))) 2)
    ((Real.exp_le_exp.mpr ht).trans exp_est.1) (Real.exp_pos _).le (by norm_num))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le w z).trans (add_le_add hw hz)) 2
  rw [channelC]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow,show ‖(0.04:ℂ)‖=(0.04:ℝ) by norm_num]
  linarith only [h1,h2]

end Wits.Gaussian.Reference.Rule
