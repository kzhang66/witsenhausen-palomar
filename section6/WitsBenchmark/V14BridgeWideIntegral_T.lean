/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeJointCharges_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
theorem tail_shift (ht : |θ-pinned| ≤ 0.00026) :
    |(force0 θ-truncForce θ)-(force0 pinned-truncForce pinned)| ≤ 1e-34 := by
  let f := fun x => force0 x - truncForce x
  have hd : ∀ z ∈ Metric.closedBall pinned 0.00026, |z-pinned| < 0.004 := by
    intro z hz
    rw [Metric.mem_closedBall,Real.dist_eq] at hz
    exact hz.trans_lt (by norm_num)
  have hh : ∀ a ∈ Metric.closedBall pinned 0.00026, ‖deriv f a‖ ≤ 1/10^31 := by
    intro a ha
    rw [Real.norm_eq_abs]
    exact (tail_rate_error (hd a ha)).2.le
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun a ha => (tail_exact (hd a ha)).differentiableAt) hh (convex_closedBall _ _)
    (Metric.mem_closedBall_self (by norm_num)) (show θ ∈ Metric.closedBall pinned 0.00026 by
      rwa [Metric.mem_closedBall,Real.dist_eq])
  simp only [Real.norm_eq_abs] at h
  exact h.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans (by norm_num))

theorem absorb {a b z : ℝ} (h : a + 1.04e-7*z^2 - 3e-21*|z| ≤ b) :
    a - 6e-34 + 1e-7*z^2 ≤ b := by
  have hs := sq_nonneg (|z|-3.75e-13)
  nlinarith only [hs,sq_abs z,h]

theorem integrate_panel {θ : ℝ} (ht : |θ-pinned| ≤ 0.00026)
    (hf : ∀ x : ℝ, |x-pinned| ≤ 0.00026 →
      |force0 x - 2.12753846153846e-7*(x-pinned)| ≤ 4.7e-9*|x-pinned| + 3e-21) :
    phaseCost pinned - 6e-34 + 1e-7*(θ-pinned)^2 ≤ phaseCost θ := by
  let z := θ-pinned
  let x := fun t : ℝ => pinned+t*z
  let f := fun t : ℝ => phaseCost (x t) - (1.04e-7*z^2)*t^2 + 3e-21*|z| *t
  let g := fun t : ℝ => force0 (x t)*z - (1.04e-7*z^2)*(2*t) + 3e-21*|z|
  have hx : ∀ t ∈ Icc (0:ℝ) 1, |x t-pinned| ≤ 0.00026 := by
    intro t hh
    dsimp [x]
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hh.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans ht
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t := by
    intro t hh
    have h₁ : HasDerivAt x z t := by
      simpa only [x,one_mul] using (((hasDerivAt_id' t).mul_const z).const_add pinned)
    have h₂ := (phase_first_variation ((hx t hh).trans_lt (by norm_num : (0.00026:ℝ)<0.004))).comp t h₁
    have h₃ : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
      simpa using (hasDerivAt_id' t).fun_pow 2
    simpa only [f,g,Function.comp_def,mul_one] using
      (h₂.fun_sub (h₃.const_mul (1.04e-7*z^2))).fun_add ((hasDerivAt_id' t).const_mul (3e-21*|z|))
  have hg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t := by
    intro t hh
    have hp := hf (x t) (hx t hh)
    rw [show x t - pinned = t*z by dsimp [x];ring, abs_mul,abs_of_nonneg hh.1] at hp
    have hm := mul_le_mul_of_nonneg_right hp (abs_nonneg z)
    rw [←abs_mul] at hm
    have hn := (abs_le.mp hm).1
    rw [add_mul,←mul_assoc _ t |z|,mul_assoc _ |z| |z|,←pow_two,sq_abs] at hn
    dsimp only [g]
    have hz : 0 ≤ t * z^2 := mul_nonneg hh.1 (sq_nonneg z)
    linear_combination hn + 5.3846153846e-11 * hz
  have h := Variation.increasing hd hg (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) (by norm_num)
  have h₁ : x 1 = θ := by dsimp [x,z];ring
  have h₀ : x 0 = pinned := by dsimp [x];ring
  dsimp only [f] at h
  rw [h₀,h₁] at h
  apply absorb
  change phaseCost pinned + 1.04e-7*z^2 - 3e-21*|z| ≤ phaseCost θ
  linarith only [h]

end Wits.Gaussian.V14.Inward.Reach.Joint

