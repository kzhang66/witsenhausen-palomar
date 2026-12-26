/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleLikelihood

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {z : ℂ}

def influence (a y : ℝ) := ((2*(a+65)+(a+65)^2*(1+a))*exp (a^2/2))*exp ((a+1)*|y|)

theorem influence_int (a : ℝ) : Integrable (influence a) noise :=
  (abs_int _).const_mul _

theorem residual_bound (hf : ∀ t, |f t| ≤ 65) (hz : ‖z‖ ≤ a) (y : ℝ) :
    ‖z-(f y:ℂ)‖ ≤ a+65 := by
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add hz (hf y)

theorem influence_bound (hf : ∀ t, |f t| ≤ 65) (hz : ‖z‖ ≤ a) (y : ℝ) :
    ‖slopeC f z y‖ ≤ influence a y := by
  have ha := (norm_nonneg _).trans hz
  have he : 1 ≤ exp |y| := Real.one_le_exp (abs_nonneg _)
  have hy : ‖(y:ℂ)-z‖ ≤ (1+a)*exp |y| := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    nlinarith only [hz,Real.add_one_le_exp |y|,mul_le_mul_of_nonneg_left he ha]
  have hh := residual_bound hf hz y
  rw [slopeC,norm_mul,influence,add_mul a 1,one_mul,Real.exp_add]
  refine (mul_le_mul (b:=(2*(a+65)+(a+65)^2*(1+a))*exp |y|)
    ((norm_add_le _ _).trans ?_) (tilt_bound hz y) (norm_nonneg _) (by positivity)).trans_eq ?_
  · rw [norm_mul,norm_mul,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    rw [add_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) he)) (by
       rw [mul_assoc];exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hh 2) hy
          (norm_nonneg _) (by positivity))
  ring

end Wits.Gaussian.Reference.Rule
