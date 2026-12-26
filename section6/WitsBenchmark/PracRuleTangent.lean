/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRulePhysical
public import Wits.ClipError
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def ray (x : ℝ) := (Ioi (0:ℝ)).indicator (fun z => exp ((-11/4)*z)) (x-70.5)

theorem ray_pos (x : ℝ) : 0 ≤ ray x :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem ray_total :
    Integrable ray ∧ Integrable (fun x => ray (-x)) ∧
      (∫ x, ray x + ray (-x)) = 8/11 := by
  have he : (∫ x, ray x) = 4/11 := by
    unfold ray
    rw [integral_sub_right_eq_self _ 70.5,integral_indicator measurableSet_Ioi,
      integral_exp_mul_Ioi (by norm_num)]
    norm_num
  have hl : (∫ x, ray (-x)) = 4/11 := (integral_neg_eq_self ray volume).trans he
  have hi : Integrable ray := by
    by_contra h
    rw [integral_undef h] at he;norm_num at he
  have hj : Integrable (fun x => ray (-x)) := by
    by_contra h
    rw [integral_undef h] at hl;norm_num at hl
  refine ⟨hi,hj,?_⟩
  rw [integral_add hi hj,he,hl];norm_num

theorem ray_upper (hx : 70.5 < x) :
    exp (-x^2/50)*x^2 ≤ 4970.25*exp (-99.405)*ray x := by
  have h1 : x ≤ 70.5*exp ((x-70.5)*2/141) := by
    linarith only [Real.add_one_le_exp ((x-70.5)*2/141)]
  have h2 := pow_le_pow_left₀ (show 0 ≤ x by linarith) h1 2
  rw [mul_pow,← Real.exp_nat_mul] at h2
  unfold ray
  rw [indicator_of_mem (show x-70.5 ∈ Ioi 0 from sub_pos.mpr hx)]
  apply (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans
  rw [mul_left_comm,← Real.exp_add,mul_assoc (4970.25:ℝ),← Real.exp_add,
    show (70.5:ℝ)^2=4970.25 by norm_num]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  push_cast
  nlinarith [sq_nonneg (x-70.5)]

theorem small_tail_scalar :
    0.08*4.2*(4970.25*exp (-99.405))*(8/11) < 1/10^40 := by
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (by linarith [Real.exp_one_gt_d9] : (2.718:ℝ) ≤ exp 1) 99
  have h2 : 1.405 ≤ exp 0.405 := by linarith only [Real.add_one_le_exp 0.405]
  have h3 := mul_le_mul h1 h2 (by norm_num) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_add,show (↑(99:ℕ):ℝ)*1 + 0.405 = 99.405 by norm_num] at h3
  rw [Real.exp_neg]
  have hp := Real.exp_pos 99.405
  field_simp
  linarith only [h3]

end Wits.Gaussian.Reference.Rule
