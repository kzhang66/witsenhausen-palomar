/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleAt5_M
public import WitsBenchmark.PracRuleAngle_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem normal_226 :
    (C:ℝ) ≤ S*unitFactor ∧ (S:ℝ)*unitFactor ≤ C+2 := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have hp : 0 < Real.sqrt (2*Real.pi) := by positivity
  rw [unitFactor,← div_eq_mul_inv]
  constructor
  · rw [le_div_iff₀ hp]
    apply le_of_sq_le_sq _ positive.le
    rw [mul_pow,hs,four_angles]
    norm_num [S,C]
    linarith only [atan5.2,atan239.1]
  rw [div_le_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hs,four_angles]
  norm_num [S,C]
  linarith only [atan5.1,atan239.2]

theorem precise_constant :
    0 ≤ (C:ℝ)/S ∧ (C:ℝ)/S ≤ unitFactor ∧ unitFactor ≤ (C:ℝ)/S+2*unitErr := by
  obtain ⟨h1,h2⟩ := normal_226
  refine ⟨div_nonneg (by positivity) positive.le,?_,?_⟩
  · rwa [div_le_iff₀ positive,mul_comm]
  rw [unitErr,← mul_div_assoc,mul_one,← add_div,le_div_iff₀ positive,mul_comm]
  exact h2

end Wits.Gaussian.Reference.Rule
