/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndTextFiniteCost_T
public import WitsBenchmark.PracRuleScale
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {D c : ℝ}

def side (F : ℂ → ℂ) (c s : ℝ) := ∫ y : ℝ in (0:ℝ)..c, F (s+y*I)

theorem side_limit (hh : ∀ x : ℝ, ∀ y ∈ [[0,c]],
    ‖F (x+y*I)‖ ≤ D * Real.exp (-(x^2/4))) (s : ℝ → ℝ) (hs : ∀ x, (s x)^2 = x^2) :
    Tendsto (fun x : ℝ => side F c (s x)) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x^2/4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
  have ht := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hp).const_mul D).mul_const |c-0|
  rw [mul_zero,zero_mul] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro x
  unfold side
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  simpa only [hs,Function.comp_apply] using hh (s x) y (uIoc_subset_uIcc hy)

theorem rectangle (ha : ∀ z : ℂ, z.im ∈ [[0,c]] → AnalyticAt ℂ F z) (r : ℝ) :
    (∫ x : ℝ in -r..r, F x) - (∫ x : ℝ in -r..r, F (x+c*I)) +
      I * side F c r - I * side F c (-r) = 0 := by
  have hd : DifferentiableOn ℂ F ([[(-r:ℂ).re, ((r:ℂ)+c*I).re]] ×ℂ
      [[(-r:ℂ).im, ((r:ℂ)+c*I).im]]) := by
    intro z hz
    apply (ha z _).differentiableAt.differentiableWithinAt
    simpa using hz.2
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    (-r) (r+c*I) hd
  simpa [side,smul_eq_mul] using he

end Wits.Gaussian.V13.Discrete
