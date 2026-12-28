module

public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# A lower bound for the optimal cost of Witsenhausen's counterexample at `k = 3/10`

The effort weight is `k = 3/10` and the standard deviation of the state is `σ = 5`. The
theorem bounds the infimum of the cost over all admissible pairs of control laws from below.
The model is that of `PALOMAR-2026-12-23-000013`, which treats all `k, σ > 0`.
-/

open MeasureTheory ProbabilityTheory

set_option autoImplicit false

noncomputable section

namespace Witsenhausen

/-- The law `N(0, σ²)` of the state. -/
def source (σ : ℝ) : Measure ℝ := gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- The law `N(0, 1)` of the noise. -/
def noise : Measure ℝ := gaussianReal 0 1

/-- A signal `s` and a receiver `h` are admissible if they are Borel measurable and both
terms of the expected cost are finite. -/
structure Admissible (σ : ℝ) (s h : ℝ → ℝ) : Prop where
  measurable_signal : Measurable s
  measurable_receiver : Measurable h
  finite_effort : Integrable (fun x => (s x - x) ^ 2) (source σ)
  finite_error : Integrable (fun w : ℝ × ℝ => (s w.1 - h (s w.1 + w.2)) ^ 2)
    ((source σ).prod noise)

/-- The expected cost `J(s, h) = k² E (s(X) - X)² + E (s(X) - h(s(X) + Z))²`. -/
def cost (k σ : ℝ) (s h : ℝ → ℝ) : ℝ :=
  k ^ 2 * ∫ x, (s x - x) ^ 2 ∂source σ +
    ∫ w, (s w.1 - h (s w.1 + w.2)) ^ 2 ∂(source σ).prod noise

/-- The optimal cost `J⋆`, the infimum over all admissible pairs. -/
def optimalCost (k σ : ℝ) : ℝ := sInf {c | ∃ s h, Admissible σ s h ∧ c = cost k σ s h}

/-- The optimal cost at `k = 3/10` and `σ = 5` exceeds `0.3127834805198`. -/
theorem lower_bound_three_tenths : 0.3127834805198 < optimalCost (3 / 10) 5 := by
  sorry

end Witsenhausen
