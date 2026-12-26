/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracChainLegal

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
variable {T : ℝ → ℝ} {N : ℕ} {F : ℤ → ℝ → ℝ} {E : Fin N → Table.Facing} {A : Prices}

theorem from_optimal (ht : T ∈ p.canonical) (hS : CompleteCenters S (R (p.fit T)))
    (hs : t ∈ Ico (0:ℝ) 1) (A : Prices) :
    ∃ V, labeled S (p.fit T) t V ∧ A.program.Complete (lengthCost A.program S V) ∧
        Traced S (R (p.fit T)) A.program t (lengthCost A.program S V) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact every_shift (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv hS hs A

def Billed (A : Prices) (S : Finset ℝ) (h C : ℝ → ℝ) :=
  ∀ t ∈ Ico (0:ℝ) 1, ∀ V, labeled S h t V → (lengthCost A.program S V:ℝ) ≤ 10^11*C t

theorem charged_path (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hS : CompleteCenters S (R (p.fit T)))
    (hF : ∀ i ∈ Numbers.window, Quote (site i) (Remote.score p T (p.fit T) (site i)) (F i))
    {D : Vertex → ℤ} (hd : A.program.Lower D 16579826864)
    (hb : Billed A S (p.fit T) (chargedSum (p.fit T) F E)) : 0.16577160197 < p.optimum := by
  apply lift_integer ht hs hk hF E hd
  intro t hx
  obtain ⟨V,hV,hc,_⟩ := from_optimal ht hS hx A
  exact ⟨_,hc,(div_le_iff₀ (by norm_num : (0:ℝ)<10^11)).mpr (by rw [mul_comm];exact hb t hx V hV)⟩

theorem charged_marks (ht : T ∈ p.canonical) (hS : CompleteCenters S (R (p.fit T)))
    {C : ℝ → ℝ} (hb : Billed A S (p.fit T) C) :
    Realizes A.program S (R (p.fit T)) (fun t => 10^11*C t) := by
  intro t hx
  obtain ⟨V,hV,_,hc⟩ := from_optimal ht hS hx A
  exact ⟨_,hc,hb t hx V hV⟩


end Wits.Gaussian.Local.Chain
