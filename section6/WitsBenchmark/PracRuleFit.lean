/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleEnvelope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}

def mom (w u : ι → ℝ) (k : ℕ) := ∑ i, w i * (u i)^k
def fitValue (w u : ι → ℝ) := mom w u 1/mom w u 0
def fitCost (w u : ι → ℝ) := mom w u 2-(mom w u 1)^2/mom w u 0
def sumLoss (w u : ι → ℝ) (a : ℝ) := ∑ i, w i * (u i-a)^2

theorem zeroth (w u : ι → ℝ) : mom w u 0 = ∑ i, w i := by simp [mom]

theorem moment_one (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |u i| ≤ 65) :
    |mom w u 1| ≤ 65*mom w u 0 := by
  rw [zeroth,mom,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul,pow_one,abs_of_nonneg (hw i),mul_comm]
  exact mul_le_mul_of_nonneg_right (hu i) (hw i)

theorem zeroth_nn (hw : ∀ i, 0 ≤ w i) (u : ι → ℝ) :
    0 ≤ mom w u 0 := by rw [zeroth];exact Finset.sum_nonneg fun i _ => hw i

theorem fit_range (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |u i| ≤ 65) :
    |fitValue w u| ≤ 65 := by
  rw [fitValue,abs_div,abs_of_nonneg (zeroth_nn hw _)]
  rcases (zeroth_nn hw u).eq_or_lt with h|h
  · rw [← h,div_zero];norm_num
  exact (div_le_iff₀ h).mpr (moment_one hw hu)

theorem loss_expand (w u : ι → ℝ) (a : ℝ) :
    sumLoss w u a = mom w u 2-2*a*mom w u 1+a^2*mom w u 0 := by
  simp only [sumLoss,mom,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem fitted_identity (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |u i| ≤ 65) (a : ℝ) :
    sumLoss w u a = fitCost w u + mom w u 0*(a-fitValue w u)^2 := by
  rw [loss_expand,fitCost,fitValue]
  by_cases hn : mom w u 0 = 0
  · have hh := moment_one hw hu
    rw [hn,mul_zero,abs_nonpos_iff] at hh
    rw [hn,hh];ring
  field_simp
  ring

theorem best_fit (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |u i| ≤ 65) :
    sumLoss w u (fitValue w u) = fitCost w u := by
  rw [fitted_identity hw hu,sub_self];ring

theorem compared_fit (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |u i| ≤ 65) (a : ℝ) :
    fitCost w u ≤ sumLoss w u a := by
  rw [fitted_identity hw hu]
  exact le_add_of_nonneg_right (mul_nonneg (zeroth_nn hw _) (sq_nonneg _))

end Wits.Gaussian.Reference.Rule
