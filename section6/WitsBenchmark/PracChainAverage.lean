/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainAllowance

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

open Parameters
variable {T : ℝ → ℝ} {A : Prices} {D : Vertex → ℤ}

def fullCost (S : Finset ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  total Numbers.window scaled (quotes S h) t + ∑ z ∈ S, allowance S h z t

theorem full_expectation (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hS : CompleteCenters S (R (p.fit T))) :
    Integrable (fullCost S (p.fit T)) uniform ∧
    (∫ t, fullCost S (p.fit T) t ∂uniform) ≤ p.optimum+1/37500 := by
  obtain ⟨h1,h2⟩ := debit_row ht hs hk (source_quotes ht hk hS)
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have ha (z : ℝ) := expected (post_cont _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv S z
  have hi (z : ℝ) (_ : z ∈ S) := (ha z).1
  have h3 := integrable_finsetSum S hi
  refine ⟨h1.add h3,?_⟩
  unfold Parameters.fit at h1 h2
  unfold fullCost Parameters.fit
  rw [integral_add h1 h3,integral_finsetSum _ hi]
  exact (add_le_of_nonpos_right (Finset.sum_nonpos fun z _ => (ha z).2)).trans h2

theorem full_bound (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hS : CompleteCenters S (R (p.fit T))) (hd : A.program.Lower D 16579826864)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, ∀ V, labeled S (p.fit T) t V →
      Payments A.program S (p.fit T) t V (fun x => allowance S (p.fit T) x t)) :
    0.16577160197 < p.optimum := by
  obtain ⟨h1,h2⟩ := full_expectation ht hs hk hS
  apply Reference.path_bound h1 _ h2
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico (a:=(0:ℝ)) (b:=1))] with t ht'
  obtain ⟨V,hV,hc,_⟩ := from_optimal ht hS ht' A
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hl : linked A.program S V := fun _ _ => actual_link (post_cont _) (post_mono _)
    (by have := p.hs;positivity) (Remote.canonical_policy ht).recv hS ht' hV
  exact le_trans (div_le_div_of_nonneg_right
    (by exact_mod_cast hd.any_path hc : (16579826864:ℝ) ≤ lengthCost A.program S V)
      (by norm_num : (0:ℝ) ≤ 10^11)) (total_paid hl (hp t ht' V hV))

end Wits.Gaussian.Local.Chain
