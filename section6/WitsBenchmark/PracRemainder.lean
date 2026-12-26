/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import WitsBenchmark.PracTaylor

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem slope_exp (x : ℝ) : (1-x)*exp x ≤ 1 := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  linarith

theorem bound_neg (hx : 0 ≤ x) : x-2+(x+2)*exp (-x) ≥ 0 := by
  let f := fun y : ℝ => (y-2)*exp y+(y+2)
  have h (t : ℝ) : HasDerivAt f (1-(1-t)*exp t) t := by
    unfold f
    convert ((((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
      ((hasDerivAt_id' t).add_const 2)) using 1
    ring
  have hm := monotone_of_deriv_nonneg (f := f) (fun t => (h t).differentiableAt)
    (fun t => by rw [(h t).deriv];exact sub_nonneg.mpr (slope_exp t))
  have he := hm hx
  simp [f] at he
  apply le_of_mul_le_mul_right _ (Real.exp_pos x)
  rw [zero_mul,add_mul,mul_assoc (x+2),← Real.exp_add,neg_add_cancel,Real.exp_zero]
  linarith only [he]

theorem G_floor (x : ℝ) : 1 ≤ (2+|x|)*G x := by
  rcases le_or_gt 0 x with hx|hx
  · have hg := G_mono hx
    rw [G_base] at hg
    nlinarith [abs_nonneg x]
  have h := bound_neg (neg_nonneg.mpr hx.le)
  rw [neg_neg] at h
  rw [abs_of_neg hx]
  apply le_of_mul_le_mul_left _ (sq_pos_of_neg hx)
  linarith only [h,congrArg (fun y : ℝ => (2-x)*y) (G_eq x)]

theorem neg_square (hx : x ≤ 0) : (exp x-1)^2 ≤ 2*(exp x-1-x) := by
  let f := fun t : ℝ => (exp t-1)^2-2*(exp t-1-t)
  have h (t : ℝ) : HasDerivAt f (2*(exp t-1)^2) t := by
    unfold f
    convert ((((Real.hasDerivAt_exp t).sub_const 1).pow 2).sub
      ((((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)).const_mul 2)) using 1
    ring
  have hm := monotone_of_deriv_nonneg (f := f) (fun t => (h t).differentiableAt)
    (fun t => by rw [(h t).deriv];positivity)
  have he := hm hx
  simpa [f,sub_nonpos] using he

theorem pos_square (hx : 0 ≤ x) : (exp x-1)^2 ≤ 2*exp x*(exp x-1-x) := by
  have ht := mul_le_mul_of_nonneg_right (Real.self_le_sinh_iff.mpr hx) (Real.exp_pos x).le
  rw [Real.sinh_eq,div_mul_eq_mul_div,sub_mul,← Real.exp_add (-x),neg_add_cancel,Real.exp_zero] at ht
  linarith only [ht]

theorem square_both (x : ℝ) : (exp x-1)^2 ≤ 2*(1+exp x)*(exp x-1-x) := by
  have h : 0 ≤ exp x-1-x := by linarith [Real.add_one_le_exp x]
  rcases le_total 0 x with hx|hx
  · linarith only [pos_square hx,h]
  linarith only [neg_square hx,mul_nonneg (Real.exp_pos x).le h]

end Wits.Gaussian.Local.Low.GridBound
