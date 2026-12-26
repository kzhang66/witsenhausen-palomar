/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleSlope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Low
def riskC (f : ℝ → ℝ) (z : ℂ) := ∫ y, lossC f z y ∂noise

theorem norm_major (hf : ∀ t, |f t| ≤ 65) (z : ℂ) (y : ℝ) :
    ‖lossC f z y‖ ≤ ((‖z‖+65)^2*exp (z.im^2/2))*likelihood z.re y := by
  rw [lossC,norm_mul,norm_pow,tilt_norm,mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (residual_bound hf le_rfl y) 2)
    (by unfold likelihood;positivity)

theorem measurable_loss (hm : Measurable f) (z : ℂ) :
    Measurable (lossC f z) := by
  have ht : Continuous (tiltC z) := by unfold tiltC;fun_prop
  unfold lossC
  fun_prop

theorem loss_int (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65) (z : ℂ) :
    Integrable (lossC f z) noise :=
  ((tilt_total _).1.const_mul _).mono' (measurable_loss hm z).aestronglyMeasurable
    (.of_forall (norm_major hf z))

theorem risk_entire (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65) :
    Differentiable ℂ (riskC f) := by
  intro z
  have hs : Measurable (slopeC f z) := by
    have ht : Continuous (tiltC z) := by unfold tiltC;fun_prop
    unfold slopeC
    fun_prop
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=noise)
    (F:=lossC f) (F':=slopeC f) (Metric.ball_mem_nhds _ (show (0:ℝ)<1 by norm_num))
    (.of_forall fun w => (measurable_loss hm w).aestronglyMeasurable) (loss_int hm hf z)
    hs.aestronglyMeasurable
    (.of_forall fun y w hw => influence_bound hf (z:=w)
       (a:=‖z‖+1) (by
         rw [Metric.mem_ball] at hw
         rw [dist_eq_norm] at hw
         linarith only [norm_sub_norm_le w z,hw]) y)
    (influence_int _) (.of_forall fun y w _ => derivative_loss f w y)
  exact hh.2.differentiableAt

theorem norm_risk (hf : ∀ t, |f t| ≤ 65) (z : ℂ) :
    ‖riskC f z‖ ≤ (‖z‖+65)^2*exp (z.im^2/2) := by
  have hh := norm_integral_le_of_norm_le ((tilt_total _).1.const_mul _)
    (.of_forall (norm_major hf z))
  rwa [integral_const_mul,(tilt_total _).2,mul_one] at hh

theorem risk_on_real (hm : Measurable f) (x : ℝ) : riskC f x = (R f x:ℂ) := by
  have he : lossC f x = fun y => (((x-f y)^2*likelihood x y:ℝ):ℂ) := by
    funext y
    unfold lossC likelihood tiltC
    push_cast
    rfl
  rw [riskC,he,integral_complex_ofReal]
  congr 1
  rw [(Resolution.unit_pdf _).2,translated _ hm]
  simp_rw [mul_assoc,tilt_pdf]

end Wits.Gaussian.Reference.Rule
