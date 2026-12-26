/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14AdjacentStats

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

def fixedSlope (μ : Measure ℝ) (x z : ℝ) := 2*(x-post μ (x+z))*(1-deriv (post μ) (x+z))
def fixedCurve (μ : Measure ℝ) (x z : ℝ) :=
  (1-deriv (post μ) (x+z))^2 + (post μ (x+z)-x)*deriv (deriv (post μ)) (x+z)

theorem fixed_first (μ : Measure ℝ) [IsProbabilityMeasure μ] (x z : ℝ) :
    HasDerivAt (fun x => (x-post μ (x+z))^2) (fixedSlope μ x z) x := by
  have h := (posterior_variance μ (x+z)).differentiableAt.hasDerivAt
  have h₁ := h.comp x ((hasDerivAt_id' x).add_const z)
  refine HasDerivAt.congr_deriv (((hasDerivAt_id' x).sub h₁).pow 2) (Eq.symm ?_)
  unfold fixedSlope
  simp [Function.comp_def]

theorem Strip.fixed_second (hs : Strip μ w b) (x z : ℝ) :
    HasDerivAt (fun x => fixedSlope μ x z) (2*fixedCurve μ x z) x := by
  have h₁ := (posterior_variance μ (x+z)).differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).add_const z)
  have h₂ := (hs.post_second (x+z)).differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).add_const z)
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id' x).fun_sub h₁).const_mul 2).fun_mul (h₂.const_sub 1)) (Eq.symm ?_)
  unfold fixedCurve
  simp only [Function.comp_apply]
  ring

theorem Strip.dom (hs : Strip μ w b) (x : ℝ) :
    ∃ K : ℝ, ∀ t, |t-x| ≤ 1 → ∀ z, |fixedSlope μ t z| ≤ K ∧ |2*fixedCurve μ t z| ≤ K := by
  let C := |x|+1+2*w
  let B := 1+w^2
  have hw := hs.pos
  have hc : 0 ≤ C := by unfold C; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨2*C*B+2*(B^2+C*(2*w*w^2)),?_⟩
  intro t ht z
  have hp : |t-post μ (t+z)| ≤ C := by
    unfold C
    linarith only [abs_sub t (post μ (t+z)),hs.abs_mean (t+z),
      abs_sub_le t x 0,show |t-0|=|t| by simp,show |x-0|=|x| by simp,ht]
  have hv := (hs.var_bounds (t+z))
  have hd : |1-deriv (post μ) (t+z)| ≤ B := by
    unfold B
    apply abs_le.mpr
    constructor <;> linarith only [hv.1,hv.2.2,sq_nonneg w]
  have h3 := (hs.third_bounds (t+z)).trans (mul_le_mul_of_nonneg_left hv.2.2
    (show 0 ≤ 2*w by positivity))
  constructor
  · rw [fixedSlope,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply le_add_of_le_of_nonneg _ (by positivity)
    gcongr
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),fixedCurve]
  apply le_add_of_nonneg_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_pow,abs_mul,abs_sub_comm (post μ (t+z))]
  exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hd 2)
    (mul_le_mul hp h3 (abs_nonneg _) hc)
end Wits.Gaussian.V14.Adjacent
