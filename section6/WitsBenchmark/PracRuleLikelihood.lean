/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleError
public import WitsBenchmark.PracTilt

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Low

def tiltC (z : ℂ) (y : ℝ) := Complex.exp (z*(y:ℂ)-z^2/2)
def lossC (h : ℝ → ℝ) (z : ℂ) (y : ℝ) := (z-(h y:ℂ))^2*tiltC z y
def slopeC (h : ℝ → ℝ) (z : ℂ) (y : ℝ) :=
  (2*(z-(h y:ℂ)) + (z-(h y:ℂ))^2*((y:ℂ)-z))*tiltC z y

theorem tilt_norm (z : ℂ) (y : ℝ) :
    ‖tiltC z y‖ = exp (z.im^2/2)*likelihood z.re y := by
  rw [tiltC,Complex.norm_exp,likelihood,← Real.exp_add]
  congr 1
  simp [pow_two,Complex.div_re]
  ring

theorem tilt_bound {z : ℂ} (ha : ‖z‖ ≤ a) (y : ℝ) :
    ‖tiltC z y‖ ≤ exp (a^2/2)*exp (a*|y|) := by
  have hl := (Complex.abs_im_le_norm z).trans ha
  have hh := (le_abs_self _).trans ((abs_mul z.re y).trans_le
    (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans ha) (abs_nonneg y)))
  rw [tilt_norm,likelihood,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hb := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at hb
  nlinarith only [hb,hh,sq_nonneg z.re]

theorem abs_int (a : ℝ) : Integrable (fun y => exp (a*|y|)) noise := by
  refine (((tilt_total a).1.add (tilt_total (-a)).1).const_mul (exp (a^2/2))).mono'
    (by apply Continuous.aestronglyMeasurable;fun_prop) (.of_forall fun y => ?_)
  simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Pi.add_apply,likelihood,mul_add,
    ← Real.exp_add]
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h,show a^2/2 + (a*y-a^2/2)=a*y by ring]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos h,show a^2/2 + (-a*y-(-a)^2/2)=a*(-y) by ring]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem derivative_loss (h : ℝ → ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt (fun w => lossC h w y) (slopeC h z y) z := by
  have ht := (((hasDerivAt_id' z).mul_const (y:ℂ)).fun_sub
    (((hasDerivAt_id' z).fun_pow 2).div_const 2)).cexp
  unfold lossC slopeC tiltC
  convert (((hasDerivAt_id' z).sub_const (h y:ℂ)).fun_pow 2).fun_mul ht using 1
  ring

end Wits.Gaussian.Reference.Rule
