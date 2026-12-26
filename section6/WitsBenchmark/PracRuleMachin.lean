/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleAngle_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Real (arctan)

theorem angle_low (hx : 0 ≤ x) : angle 64 x ≤ arctan x := by
  have he := diff_estimate (f:=fun x => arctan x-angle 64 x)
    (fun x => (Real.hasDerivAt_arctan x).sub (angle_deriv 64 x)) (by
      intro t _
      apply sub_nonneg.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      norm_num
      positivity) hx
  simpa only [Real.arctan_zero,angle_zero,sub_zero,sub_nonneg] using he

theorem angle_high (hx : 0 ≤ x) : arctan x ≤ angle 65 x := by
  have he := diff_estimate (f:=fun x => angle 65 x-arctan x)
    (fun x => (angle_deriv 65 x).sub (Real.hasDerivAt_arctan x)) (by
      intro t _
      apply sub_nonneg.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      norm_num
      positivity) hx
  simpa only [Real.arctan_zero,angle_zero,sub_zero,sub_nonneg] using he

theorem four_angles :
    Real.pi = 16*arctan (1/5)-4*arctan (1/239) := by
  have h1 : 2*arctan (1/5) = arctan (5/12) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]
    norm_num
  have h2 : 2*arctan (5/12) = arctan (120/119) := by
    rw [Real.two_mul_arctan (by norm_num) (by norm_num)]
    norm_num
  have h3 : arctan (120/119) - arctan (1/239) = Real.pi/4 := by
    rw [sub_eq_add_neg,← Real.arctan_neg,Real.arctan_add (by norm_num),
      show (((120:ℝ)/119 + -(1/239)) / (1-(120/119)* -(1/239)))=1 by norm_num,
      Real.arctan_one]
  linarith only [h1,h2,h3]

end Wits.Gaussian.Reference.Rule
