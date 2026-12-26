/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoFlight
public import WitsBenchmark.V14GeoNormal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Packet

theorem sinh_bound (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  let F : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hF (t : ℝ) : HasDerivAt F (t * Real.sinh t) t := by
    convert ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t) using 1
    ring
  have h : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    intro t ht
    have he : 0 ≤ t := interior_subset ht
    rw [(hF t).deriv]
    exact mul_nonneg he (by rw [Real.sinh_eq]; exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num))
  have h1 : F 0 = 0 := by simp [F]
  exact sub_nonneg.mp (h1.symm.le.trans (h (le_refl (0:ℝ)) hx hx))

theorem cosh_bound_pos (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp (x^2/2) := by
  let F : ℝ → ℝ := fun t => Real.cosh t * Real.exp (-(t^2/2))
  have hF (t : ℝ) : HasDerivAt F
      ((Real.sinh t - t*Real.cosh t)*Real.exp (-(t^2/2))) t := by
    refine HasDerivAt.congr_deriv ((Real.hasDerivAt_cosh t).fun_mul ((((hasDerivAt_id' t).fun_pow 2).div_const 2).fun_neg.exp)) (Eq.symm ?_)
    ring
  have h : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    intro t ht
    have he : 0 ≤ t := interior_subset ht
    rw [(hF t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sinh_bound he)) (Real.exp_pos _).le
  have h1 : F 0 = 1 := by simp [F]
  have h2 := (h (le_refl (0:ℝ)) hx hx).trans h1.le
  simpa only [F,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] using h2

theorem paired_exps (x : ℝ) : Real.exp x + Real.exp (-x) ≤ 2*Real.exp (x^2/2) := by
  have h := cosh_bound_pos (abs_nonneg x)
  rw [Real.cosh_abs,sq_abs,Real.cosh_eq] at h
  linarith

theorem ratio_exchange (hx : 0 < x) (hy : 0 < y) : 2 ≤ x/y+y/x := by
  rw [div_add_div _ _ hy.ne' hx.ne',le_div_iff₀ (mul_pos hy hx)]
  linarith only [sq_nonneg (x-y)]

theorem paired_div (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    4/(x+y) ≤ z/x+z⁻¹/y := by
  rw [div_le_iff₀ (add_pos hx hy)]
  have h1 := ratio_exchange hz zero_lt_one
  have h2 := ratio_exchange (mul_pos hz hy) hx
  rw [div_one,one_div] at h1
  calc
    (4:ℝ) ≤ (z+z⁻¹)+(z*y/x+x/(z*y)) := by linarith only [h1,h2]
    _ = _ := by field_simp;ring

end Wits.Gaussian.V14.Geo
