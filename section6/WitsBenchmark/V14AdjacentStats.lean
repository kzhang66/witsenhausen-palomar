/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14AdjacentCubic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Local.Scatter
theorem Strip.var_bounds (hs : Strip μ w b) (y : ℝ) :
    0 ≤ deriv (post μ) y ∧
    deriv (post μ) y ≤ (post μ y+b)*(2*w-b-post μ y) ∧ deriv (post μ) y ≤ w^2 := by
  have h0 : 0 ≤ deriv (post μ) y := by
    rw [(posterior_variance μ y).deriv]
    exact div_nonneg (loss_nonneg _ _ _) (Zpos _ _).le
  have he := hs.cubic y 0 (-1) (2*w-2*b-2*post μ y) ((post μ y+b)*(2*w-b-post μ y)) (by
    filter_upwards [hs.span] with u hu
    have h1 := mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)
    unfold moments
    linarith only [h1])
  refine ⟨h0,by linarith only [he],?_⟩
  linarith only [he,sq_nonneg (post μ y+b-w)]

theorem Strip.third_bounds (hs : Strip μ w b) (y : ℝ) :
    |deriv (deriv (post μ)) y| ≤ 2*w*deriv (post μ) y := by
  have h2 (u : ℝ) (hu : -b ≤ u ∧ u ≤ 2*w-b) : |u-post μ y| ≤ 2*w := by
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2,(hs.mean y).1,(hs.mean y).2]
  rw [abs_le]
  constructor
  · have he := hs.cubic y 1 (2*w) 0 0 (by
      filter_upwards [hs.span] with u hu
      unfold moments
      linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (h2 u hu)).1 (sq_nonneg (u-post μ y))])
    linarith only [he]
  have he := hs.cubic y (-1) (2*w) 0 0 (by
    filter_upwards [hs.span] with u hu
    unfold moments
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (h2 u hu)).2 (sq_nonneg (u-post μ y))])
  linarith only [he]
end Wits.Gaussian.V14.Adjacent
