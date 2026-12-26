/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

theorem sharp_exp_abs (x : ℝ) : x*exp (-(x^2)/2) ≤ 0.607 := by
  rcases le_or_gt x 0 with hx|hx
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le).trans (by norm_num)
  have he := Real.add_one_le_exp (x^2/2-1/2)
  have h1 : x ≤ exp (x^2/2-1/2) := by linarith only [he,sq_nonneg (x-1)]
  apply le_trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  rw [← Real.exp_add,show x^2/2-1/2+ -(x^2)/2 = -(1/2) by ring, Real.exp_neg,
    inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  have h2 : exp 1 = exp ((1:ℝ)/2)^2 := by
    rw [sq,← Real.exp_add];norm_num
  nlinarith only [h2,Real.exp_one_gt_d9,Real.exp_pos (1/2)]

theorem right_unbounded (hy : 0 ≤ y) (hc : 0 ≤ c) (d : ℝ) :
    heightScore c y d ≤ (y+0.607)*exp (y^2/2) := by
  have he : likelihood d y = exp (-(d-y)^2/2)*exp (y^2/2) := by
    rw [likelihood,← Real.exp_add]
    ring_nf
  rw [heightScore,he,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have h1 := sharp_exp_abs (d-y)
  have h2 := Real.exp_le_one_iff.mpr (show -(d-y)^2/2 ≤ 0 by nlinarith [sq_nonneg (d-y)])
  linarith only [h1,mul_le_mul_of_nonneg_left h2 hy,mul_nonneg hc (Real.exp_pos (-(d-y)^2/2)).le]

theorem right_inside (hy : 0 ≤ y) (hc : 0 ≤ c) (hd : d ≤ b) (hb : 0 ≤ b) :
    heightScore c y d ≤ b*exp (b*y) := by
  unfold heightScore likelihood
  apply le_trans (mul_le_mul_of_nonneg_right (show d-c ≤ b by linarith) (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [sq_nonneg d,mul_le_mul_of_nonneg_right hd hy])) hb

theorem left_inside (hy : 0 ≤ y) (hc : 0 ≤ c) (hd : d ∈ Icc (-0.46:ℝ) 0) :
    heightScore c y d ≤ -(c*exp (-0.46*y-0.46^2/2)) := by
  rw [heightScore,← neg_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (show d-c ≤ -c by linarith only [hd.2])
    (show 0 ≤ likelihood d y from (Real.exp_pos _).le))
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hd.1 hy,
    mul_nonneg (sub_nonneg.mpr hd.1) (show 0 ≤ 0.46-d by linarith only [hd.2])]

end Wits.Gaussian.Local.Low
