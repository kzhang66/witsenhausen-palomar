/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracSiteWeights
public import Wits.Benchmark

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

variable {T : ℝ → ℝ} {Q : ℤ → ℝ} {F : ℤ → ℝ → ℝ}

def total (S : Finset ℤ) (Q : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (t : ℝ) :=
  ∑ i ∈ S, Q i*F i t

theorem debit (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (S : Finset ℤ) (hQ : ∀ i ∈ S, 0 ≤ Q i ∧ Q i ≤ siteMass p i)
    (hF : ∀ i ∈ S, Quote (site i) (Remote.score p T (p.fit T) (site i)) (F i)) :
    Integrable (total S Q F) uniform ∧
    (∫ t, total S Q F t ∂uniform) ≤ p.optimum + 1/37500 := by
  obtain ⟨h1,h2⟩ := site_budget ht hs hk S hQ
  have hi (i : ℤ) (h : i ∈ S) : Integrable (fun t => Q i*F i t) uniform :=
    (quote_avg (hF i h)).1.const_mul _
  refine ⟨integrable_finsetSum S hi,?_⟩
  unfold total
  rw [integral_finsetSum S hi]
  simp_rw [integral_const_mul]
  refine le_trans (Finset.sum_le_sum (fun i hi' =>
    mul_le_mul_of_nonneg_left (quote_avg (hF i hi')).2 (hQ i hi').1)) ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  linarith only [h1,h2]

theorem path_price (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (S : Finset ℤ) (hQ : ∀ i ∈ S, 0 ≤ Q i ∧ Q i ≤ siteMass p i)
    (hF : ∀ i ∈ S, Quote (site i) (Remote.score p T (p.fit T) (site i)) (F i))
    (hmin : ∀ t ∈ Ico (0:ℝ) 1, 16579826864/10^11 ≤ total S Q F t) :
    0.16577160197 < p.optimum := by
  obtain ⟨hi,he⟩ := debit ht hs hk S hQ hF
  have h : ∀ᵐ t ∂uniform, 16579826864/10^11 ≤ total S Q F t :=
    (ae_restrict_mem measurableSet_Ico).mono hmin
  exact Reference.path_bound hi h he

end Wits.Gaussian.Local.Sites
