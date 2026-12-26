/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleCloudPrice_M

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

theorem optimal_noise (h : Cloud m u) :
    Integrable (pointPrice m u) ∧
    fittedNoise m u = ∑ i, m i * R (posterior m u) (u i) := by
  have he (y) : sumLoss (vector m u y) u (posterior m u y) = pointPrice m u y :=
    best_fit (vector_positive h y) h.signal
  simpa only [he,fittedNoise] using cloud_risk m u (posterior_receiver h)

theorem noise_minimum (h : Cloud m u) (hf : Receiver f) :
    fittedNoise m u ≤ ∑ i, m i * R f (u i) := by
  rw [← (cloud_risk m u hf).2]
  exact integral_mono (optimal_noise h).1 (cloud_risk m u hf).1
    fun y => compared_fit (vector_positive h y) h.signal (f y)

def gaussianPrice (m x u : ι → ℝ) :=
  (∑ i, m i * (0.04*(x i-u i)^2)) + fittedNoise m u

def atomPrice (m x u : ι → ℝ) (f : ℝ → ℝ) :=
  ∑ i, m i*row 0.04 (R f) (x i) (u i)

theorem atom_decompose (m x u : ι → ℝ) (f : ℝ → ℝ) :
    atomPrice m x u f = (∑ i, m i * (0.04*(x i-u i)^2)) + ∑ i, m i * R f (u i) := by
  rw [atomPrice,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold row;ring

theorem cloud_optimum (h : Cloud m u) (x : ι → ℝ) :
    optimal (atomPrice m x u) = gaussianPrice m x u := by
  apply le_antisymm
  · have hn : Nonnegative (atomPrice m x u) := by
      intro g _
      rw [atom_decompose]
      exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (h.mass i)
        (mul_nonneg (by norm_num) (sq_nonneg _)))
        (Finset.sum_nonneg fun i _ => mul_nonneg (h.mass i) (R_nn _ _))
    apply (inf_below hn (posterior_receiver h)).trans_eq
    rw [atom_decompose,gaussianPrice,(optimal_noise h).2]
  apply below_inf
  intro f hf
  rw [atom_decompose]
  exact add_le_add le_rfl (noise_minimum h hf)

end Wits.Gaussian.Reference.Rule
