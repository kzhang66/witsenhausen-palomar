/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathCrossNumeric

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {W : ℝ → ℝ} {l : ℝ}

def halfCost (W : ℝ → ℝ) (l x : ℝ) :=
  Wits.Variation.P x (x-l)/l^2 * W x

structure LogSlopes (W : ℝ → ℝ) : Prop where
  positive : ∀ x, 0 < W x
  smooth : ∀ x, DifferentiableAt ℝ (fun t => Real.log (W t)) x
  left : ∀ x, x ≤ 0 → 4.6 ≤ deriv (fun t => Real.log (W t)) x
  mid : ∀ x ∈ Icc (0:ℝ) 1.4, 3.3 ≤ deriv (fun t => Real.log (W t)) x
  last : ∀ x ∈ Icc (1.4:ℝ) 1.8, 0 ≤ deriv (fun t => Real.log (W t)) x

theorem tilt (h : LogSlopes W) {x y m : ℝ} (hx : x ≤ y)
    (hd : ∀ t ∈ Icc x y, m ≤ deriv (fun r => Real.log (W r)) t) :
    W x ≤ Real.exp (m*(x-y))*W y := by
  have he := slope_gives_increment hx (fun t _ => (h.smooth t).hasDerivAt) hd
  have hm : Real.log (W x) ≤ m*(x-y)+Real.log (W y) := by linarith
  have hh := Real.exp_le_exp.mpr hm
  rwa [Real.exp_log (h.positive x),Real.exp_add,Real.exp_log (h.positive y)] at hh

def negTail (x : ℝ) := -1.02 * Real.exp (-3.3*1.4)*Real.exp (4.6*x)

theorem half_left (h : LogSlopes W) (hl : 5.5 ≤ l) {x : ℝ} (hx : x ≤ 0) :
    negTail x*W 1.4 ≤ halfCost W l x := by
  have h₀ := tilt h (m:=4.6) hx (fun t ht => h.left t ht.2)
  have h₁ := tilt h (by norm_num : (0:ℝ) ≤ 1.4) h.mid
  rw [sub_zero] at h₀
  rw [show (3.3:ℝ)*(0-1.4) = -3.3*1.4 by norm_num] at h₁
  have hu := h₀.trans (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
  unfold negTail halfCost
  linarith only [hu,mul_le_mul_of_nonneg_right (negative_part x l hl) (h.positive x).le]

theorem half_mid (h : LogSlopes W) (hl : 5.5 ≤ l) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1.4) :
    negativeB x*W 1.4 ≤ halfCost W l x := by
  have h₀ : W x ≤ exponential x*W 1.4 :=
    tilt h hx.2 (fun t ht => h.mid t ⟨hx.1.trans ht.1,ht.2⟩)
  rw [negativeB,mul_assoc,halfCost]
  exact (mul_le_mul_of_nonpos_left h₀ (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
      (test_lower hl hx.1 (by linarith [hx.2]))) (h.positive x).le)

theorem half_last (h : LogSlopes W) (hl : 5.5 ≤ l) {x : ℝ} (hx : x ∈ Icc (1.4:ℝ) 1.8) :
    testB x*W 1.4 ≤ halfCost W l x := by
  have h₀ := tilt h (m:=0) hx.1 (fun t ht => h.last t ⟨ht.1,ht.2.trans hx.2⟩)
  rw [zero_mul,Real.exp_zero,one_mul] at h₀
  exact mul_le_mul (test_lower hl (by linarith [hx.1]) hx.2) h₀
    (h.positive _).le (positive_after hl hx.1 (by linarith [hx.2])).le

theorem tail_integral {a : ℝ} :
    -1.02 * Real.exp (-3.3*1.4)/4.6 ≤ ∫ x in a..0, negTail x := by
  have hd (x : ℝ) : HasDerivAt (fun t => negTail t / 4.6) (negTail x) x := by
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).const_mul 4.6).exp.const_mul
      (-1.02 * Real.exp (-3.3*1.4))).div_const 4.6)) ?_
    unfold negTail;ring
  have hi : Continuous negTail := by unfold negTail;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hi.intervalIntegrable _ _)]
  simp only [negTail,mul_zero,Real.exp_zero,mul_one]
  exact (le_sub_self_iff _).mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (Real.exp_pos _).le) (Real.exp_pos _).le) (by norm_num))

end Wits.Gaussian.V13.FixedPath
