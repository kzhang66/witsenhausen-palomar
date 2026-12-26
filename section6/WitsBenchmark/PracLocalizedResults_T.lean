/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracLocated

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Location
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Parameters Route Marked
variable {T : ℝ → ℝ} {F : ℤ → ℝ → ℝ} {N : ℕ} {E : Fin N → Table.Facing}
variable {P : Program} {D : Vertex → ℤ} {S : Finset ℝ}


theorem center_set_exists (ht : T ∈ p.canonical) :
    ∃ S, CompleteCenters S (R (p.fit T)) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hh := finite_set (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv
  exact ⟨hh.toFinset,fun _ => hh.mem_toFinset⟩

end Wits.Gaussian.Local.Location
