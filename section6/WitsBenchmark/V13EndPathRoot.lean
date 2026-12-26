/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathSameNumeric
public import WitsBenchmark.V13EndPathFar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

theorem same_root : ∃ r ∈ Icc (1.19:ℝ) 1.2, sameP r = 0 ∧
    (∀ x, 0 ≤ x → x < r → sameP x < 0) ∧
    (∀ x, r < x → 0 < sameP x) ∧ (∀ x, 0 < x → sameP x = 0 → x = r) := by
  have hc : Continuous sameP := by unfold sameP;fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (1.19:ℝ) ≤ 1.2)
    hc.continuousOn (show (0:ℝ) ∈ Icc (sameP 1.19) (sameP 1.2) by
      constructor <;> norm_num [sameP])
  have hp (x : ℝ) : 0 < x^2+r^2-1.2178 := by nlinarith [hr.1,sq_nonneg x]
  have hf (x : ℝ) : sameP x = (x^2-r^2)*(x^2+r^2-1.2178) := by
    unfold sameP at he ⊢
    linarith only [he]
  have hl (x : ℝ) (hx : 0 ≤ x) (ht : x < r) : sameP x < 0 := by
    rw [hf];exact mul_neg_of_neg_of_pos (by nlinarith) (hp _)
  have hu (x : ℝ) (hx : r < x) : 0 < sameP x := by
    rw [hf];exact mul_pos (by nlinarith [hr.1]) (hp _)
  refine ⟨r,hr,he,hl,hu,fun x hx hy => ?_⟩
  rcases lt_trichotomy x r with h|h|h
  · exact False.elim ((hl x hx.le h).ne hy)
  · exact h
  · exact False.elim ((hu x h).ne' hy)

theorem radial_sign (x : ℝ) : 0 ≤ sameP x*sameTest x := by
  rw [sameTest,testM,mul_left_comm]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have ht : 0 ≤ threshold x := by unfold threshold;split_ifs <;> norm_num
  rcases le_total (sameP x) 0 with h|h
  · rw [min_eq_left h,max_eq_right h,zero_mul,zero_div,add_zero]
    exact mul_self_nonneg _
  · rw [min_eq_right h,max_eq_left h,zero_add]
    positivity

theorem replace_cosh (b : ℝ) :
    ∃ r ∈ Icc (1.19:ℝ) 1.2, sameP r = 0 ∧
      ∀ x, 0 ≤ x → Real.cosh (b*r)*sameTest x ≤ Real.cosh (b*x)*sameTest x := by
  obtain ⟨r,hr,he,hl,hu,_⟩ := same_root
  refine ⟨r,hr,he,fun x hx => ?_⟩
  have hm (z t : ℝ) (h : 0 ≤ z) (hle : z ≤ t) :
      Real.cosh (b*z) ≤ Real.cosh (b*t) := by
    rw [Real.cosh_le_cosh,abs_mul,abs_mul,abs_of_nonneg h,abs_of_nonneg (h.trans hle)]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  rcases lt_trichotomy x r with h|h|h
  · have ht : sameTest x ≤ 0 := by
      exact le_of_not_gt fun hk => (mul_neg_of_neg_of_pos (hl x hx h) hk).not_ge (radial_sign x)
    exact mul_le_mul_of_nonpos_right (hm x r hx h.le) ht
  · rw [h]
  · have ht : 0 ≤ sameTest x := by
      exact le_of_not_gt fun hk => (mul_neg_of_pos_of_neg (hu x h) hk).not_ge (radial_sign x)
    exact mul_le_mul_of_nonneg_right (hm r x (by linarith [hr.1]) h.le) ht

end Wits.Gaussian.V13.FixedPath
