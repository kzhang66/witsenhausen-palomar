/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainRank
public import WitsBenchmark.PracChainType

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

def arrival (P : Program) (S : Finset ℝ) (V : ℝ → Vertex) (x : ℝ) :=
  P.price (V x)+match predC S x with
    | none => P.start (V x)
    | some y => P.between (V y) (V x)

def initialCost (P : Program) (S : Finset ℝ) (V : ℝ → Vertex) (x : ℝ) :=
  ∑ y ∈ S.filter (fun y => y ≤ x), arrival P S V y

def lengthCost (P : Program) (S : Finset ℝ) (V : ℝ → Vertex) :=
  if h : S.Nonempty then (∑ y ∈ S, arrival P S V y)+P.finish (V (S.max' h)) else P.empty

def linked (P : Program) (S : Finset ℝ) (V : ℝ → Vertex) :=
  ∀ a z, Consecutive S a z → P.allowed (V a) (V z)

theorem initial (ha : a ∈ S) (hp : predC S a=none) :
    initialCost P S V a = P.price (V a)+P.start (V a) := by
  have he : S.filter (fun y => y ≤ a)={a} := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun ⟨h,k⟩ => le_antisymm k (starts_here.mp hp y h),by rintro rfl;exact ⟨ha,le_rfl⟩⟩
  rw [initialCost,he,Finset.sum_singleton,arrival,hp]

theorem increase (hc : Consecutive S a z) (P : Program) (V : ℝ → Vertex) :
    initialCost P S V z = P.price (V z)+(initialCost P S V a+P.between (V a) (V z)) := by
  have he : S.filter (fun x => x ≤ z)=insert z (S.filter (fun x => x ≤ a)) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨hy,h⟩
      by_cases hh : y ≤ a
      · exact .inr ⟨hy,hh⟩
      exact .inl (le_antisymm h (hc.2.2.2 _ hy (not_le.mp hh)))
    rintro (rfl|⟨hy,h⟩)
    · exact ⟨hc.2.1,le_rfl⟩
    exact ⟨hy,h.trans hc.2.2.1.le⟩
  have hn : z ∉ S.filter (fun x => x ≤ a) := fun h => not_le.mpr hc.2.2.1 (Finset.mem_filter.mp h).2
  rw [initialCost,initialCost,he,Finset.sum_insert hn,arrival,(both_links hc).1]
  simp only
  ring

theorem finish_cost (hz : z ∈ S) (hp : succC S z=none) :
    lengthCost P S V = initialCost P S V z+P.finish (V z) := by
  have hh : S.Nonempty := ⟨z,hz⟩
  have ht := ends_here.mp hp
  have he : S.max' hh = z := le_antisymm (ht _ (Finset.max'_mem _ _)) (Finset.le_max' _ _ hz)
  have hf : S.filter (fun y => y ≤ z) = S := Finset.filter_true_of_mem ht
  rw [lengthCost,dif_pos hh,he,initialCost,hf]

end Wits.Gaussian.Local.Chain
