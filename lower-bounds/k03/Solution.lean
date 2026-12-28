module

public import Mathlib.Probability.Distributions.Gaussian.Real
import WitsBounds.FewFinal3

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

/-- The first entry's cost is the integral used in the proof of the bound. -/
private theorem expected_eq (k : ℝ) (s h : ℝ → ℝ) (a : Admissible 5 s h) :
    Four.expected k (fun x => s x - x) h = ENNReal.ofReal (cost k 5 s h) := by
  have hs : source 5 = gaussianReal 0 25 := by
    unfold source
    congr 1
    ext
    norm_num
    rfl
  have he := a.finite_effort
  have hr := a.finite_error
  rw [hs] at he hr
  have hf : Integrable (fun w : ℝ × ℝ => (s w.1 - w.1) ^ 2)
      ((gaussianReal 0 25).prod (gaussianReal 0 1)) := he.comp_fst _
  have hi : ∫ w : ℝ × ℝ, (s w.1 - w.1) ^ 2 ∂(gaussianReal 0 25).prod (gaussianReal 0 1) =
      ∫ x, (s x - x) ^ 2 ∂gaussianReal 0 25 := by
    rw [integral_fun_fst (fun x => (s x - x) ^ 2)]
    simp
  have hl : Four.loss k (fun x => s x - x) h =
      fun w : ℝ × ℝ => k ^ 2 * (s w.1 - w.1) ^ 2 + (s w.1 - h (s w.1 + w.2)) ^ 2 := by
    funext w
    simp only [Four.loss, add_sub_cancel]
  have ht := ofReal_integral_eq_lintegral_ofReal
    (f := fun w : ℝ × ℝ => k ^ 2 * (s w.1 - w.1) ^ 2 + (s w.1 - h (s w.1 + w.2)) ^ 2)
    ((hf.const_mul (k ^ 2)).add hr) (Filter.Eventually.of_forall fun w => by positivity)
  have hj : ∫ w : ℝ × ℝ, (k ^ 2 * (s w.1 - w.1) ^ 2 + (s w.1 - h (s w.1 + w.2)) ^ 2)
      ∂(gaussianReal 0 25).prod (gaussianReal 0 1) =
      k ^ 2 * ∫ x, (s x - x) ^ 2 ∂gaussianReal 0 25 +
        ∫ w : ℝ × ℝ, (s w.1 - h (s w.1 + w.2)) ^ 2 ∂(gaussianReal 0 25).prod (gaussianReal 0 1) := by
    rw [← hi, ← integral_const_mul]
    exact integral_add (hf.const_mul (k ^ 2)) hr
  unfold Four.expected
  rw [hl]
  refine ht.symm.trans ?_
  rw [hj]
  simp only [cost, hs, noise]

/-- The optimal cost at `k = 3/10` and `σ = 5` exceeds `0.3127834805198`. -/
theorem lower_bound_three_tenths : 0.3127834805198 < optimalCost (3 / 10) 5 := by
  have hb : ENNReal.ofReal 0.3127834805198 < Four.optimum (3 / 10) := WitsBounds.k3
  have hz : Admissible 5 (fun _ => 0) (fun _ => 0) := by
    refine ⟨measurable_const, measurable_const, ?_, by simp⟩
    have h := (memLp_id_gaussianReal (μ := 0) (v := ⟨5 ^ 2, sq_nonneg 5⟩) 2).integrable_sq
    simpa [source] using h
  have hle : (Four.optimum (3 / 10)).toReal ≤ optimalCost (3 / 10) 5 := by
    refine le_csInf ⟨_, _, _, hz, rfl⟩ ?_
    rintro c ⟨s, h, a, rfl⟩
    have hc : 0 ≤ cost (3 / 10) 5 s h := by
      unfold cost
      have := integral_nonneg (μ := source 5) (f := fun x => (s x - x) ^ 2)
        (fun x => sq_nonneg _)
      have := integral_nonneg (μ := (source 5).prod noise)
        (f := fun w : ℝ × ℝ => (s w.1 - h (s w.1 + w.2)) ^ 2) (fun w => sq_nonneg _)
      positivity
    refine ENNReal.toReal_le_of_le_ofReal hc ?_
    rw [← expected_eq _ s h a]
    exact iInf₂_le_of_le _ (a.measurable_signal.sub measurable_id)
      (iInf₂_le_of_le h a.measurable_receiver le_rfl)
  refine lt_of_lt_of_le ?_ hle
  have hfin : Four.optimum (3 / 10) ≠ ⊤ := by
    have e : Four.optimum (3 / 10) ≤ ENNReal.ofReal (cost (3 / 10) 5 (fun _ => 0) (fun _ => 0)) := by
      rw [← expected_eq _ _ _ hz]
      exact iInf₂_le_of_le _ (hz.measurable_signal.sub measurable_id)
        (iInf₂_le_of_le _ hz.measurable_receiver le_rfl)
    exact (lt_of_le_of_lt e ENNReal.ofReal_lt_top).ne
  refine lt_of_not_ge (fun he => hb.not_ge ?_)
  exact (ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal he)

end Witsenhausen
