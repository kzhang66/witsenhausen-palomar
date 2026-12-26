/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftDerivatives

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {x d : ℝ}
def test (cv : Bool) (t d : ℝ) (m : ℝ → ℝ) (x : ℝ) :=
  slope cv d x*m x-boosted cv t d x*(m x)^2/2

theorem curvature_tail (hd : d ∈ Icc (0:ℝ) 0.5) (hx : 5 ≤ |x|) (m : ℝ → ℝ) :
    test true 2.8 d m x ≤ x^2-1 := by
  have hi := pow_le_pow_left₀ (by norm_num) hx 2
  rw [sq_abs] at hi
  have hk : x^2-1 ≤ boosted true 2.8 d x := by
    simp only [boosted,quad,if_true]
    exact le_add_of_nonneg_right (by positivity)
  have ha : |slope true d x| ≤ x^2-1 := by
    have hh : 4*|x| ≤ x^2-1 := by
      nlinarith only [sq_abs x,hx,mul_nonneg (by linarith : 0 ≤ |x|-5) (by positivity : 0 ≤ |x|+1)]
    simp only [slope,if_true,abs_le]
    constructor <;> linarith only [hh,hi,neg_le_abs x,le_abs_self x,
      mul_le_mul_of_nonneg_right hd.2 (by linarith : 0 ≤ x^2-1),
      mul_nonneg hd.1 (by linarith : 0 ≤ x^2-1)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hs
  apply unrestricted (by linarith only [hi,hk] : 0 < boosted true 2.8 d x)
  linarith only [hs,mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ x^2-1),sq_nonneg (x^2-1)]

theorem tilted_lower (hd : d ∈ Icc (0.5:ℝ) 1) (hx : 5 ≤ |x|) :
    1 ≤ boosted false 0.85 d x := by
  simp only [boosted,quad,Bool.false_eq_true,if_false]
  rcases le_total 0 x with hp|hp
  · rw [abs_of_nonneg hp] at hx
    linarith only [hx,Real.exp_pos (-(x*d+d^2/2))]
  rw [abs_of_nonpos hp] at hx
  have hh : 2 + (-x/2-2.5) ≤ -(x*d+d^2/2) := by
    linarith only [mul_le_mul_of_nonpos_left hd.1 hp,pow_le_pow_left₀
      (by linarith only [hd.1] : 0 ≤ d) hd.2 2]
  have he : 7.2 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_gt_d9]
  have ha := mul_le_mul he (Real.add_one_le_exp (-x/2-2.5)) (by linarith) (Real.exp_pos _).le
  rw [←Real.exp_add] at ha
  linarith only [ha.trans (Real.exp_le_exp.mpr hh),hx]

theorem slope_tail (hd : d ∈ Icc (0.5:ℝ) 1) (hx : 5 ≤ |x|) (m : ℝ → ℝ) :
    test false 0.85 d m x ≤ x^2-1 := by
  have hi := pow_le_pow_left₀ (by norm_num) hx 2
  rw [sq_abs] at hi
  have hk := tilted_lower hd hx
  have hh : |slope false d x| ≤ 1+|x| := by
    simp only [slope,Bool.false_eq_true,if_false]
    apply (abs_add_le _ _).trans
    rw [abs_one,abs_mul,abs_of_nonneg (by linarith only [hd.1] : 0 ≤ d)]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hd.2)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  apply unrestricted (by linarith only [hk] : 0 < boosted false 0.85 d x)
  linarith only [hs,mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ x^2-1),
    sq_abs x,mul_nonneg (by linarith : 0 ≤ |x|-5) (by positivity : 0 ≤ |x|+1),hx]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
