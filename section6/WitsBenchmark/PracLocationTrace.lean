/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracLocationReport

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

open Route Marked
variable {P : Program} {D : Vertex → ℤ} {S : Finset ℝ} {C F : ℝ → ℝ} {W : Band}

def Realizes (P : Program) (S : Finset ℝ) (f C : ℝ → ℝ) :=
  ∀ t ∈ Ico (0:ℝ) 1, ∃ c, Traced S f P t c ∧ (c:ℝ) ≤ C t

theorem Realizes.enlarge (h : Realizes P S f F) (hb : ∀ t ∈ Ico (0:ℝ) 1, F t ≤ C t) :
    Realizes P S f C := by
  intro t ht
  obtain ⟨c,hc,hu⟩ := h t ht
  exact ⟨c,hc,hu.trans (hb t ht)⟩

theorem vertices (ht : Tests P D) (hh : Realizes P S f C) (ha : a ∈ S) : Vertices C f a := by
  have h0 (t : ℝ) (h : t ∈ Ico (0:ℝ) 1) :
      ∃ v, records v a (f a) t ∧ (vertexLabel P D v:ℝ) ≤ C t := by
    obtain ⟨c,hc,hu⟩ := hh t h
    obtain ⟨v,hv,hp⟩ := hc.node a ha
    exact ⟨v,hv,(Int.cast_le.mpr (lower_vertex ht.ref ht.lower hp)).trans hu⟩
  constructor
  · intro t h hi hf
    obtain ⟨v,hv,hp⟩ := h0 t h
    have hr := ht.through285 v (by rw [hv.1];exact hi)
      (hv.2.2 _ (by decide) (by norm_num;linarith only [hf]))
    exact le_trans (by exact_mod_cast hr) hp
  · intro t h hi hf
    obtain ⟨v,hv,hp⟩ := h0 t h
    have hr := ht.through295 v (by rw [hv.1];exact hi)
      (hv.2.2 _ (by decide) (by norm_num;linarith only [hf]))
    exact le_trans (by exact_mod_cast hr) hp
  intro t h hi hf
  obtain ⟨v,hv,hp⟩ := h0 t h
  have hr := ht.through323 v (by rw [hv.1];exact hi)
    (hv.2.2 _ (by decide) (by norm_num;linarith only [hf]))
  exact le_trans (by exact_mod_cast hr) hp

theorem pairs (ht : Tests P D) (hh : Realizes P S f C)
    (hp : PairTest P D W) (ha : Consecutive S a z) : MarkedCost W f C a z := by
  intro t h hi hj
  obtain ⟨c,hc,hu⟩ := hh t h
  obtain ⟨u,v,h1,h2,h3⟩ := hc.edge _ _ ha
  have he := hp u v h3.1 (h1.1.trans_le hi) (hj.trans_eq h2.1.symm)
  have hl := (Int.cast_le.mpr (lower_edge ht.ref ht.lower h3)).trans hu
  have hg : green u ∧ green v ↔ typeGG f a z := and_congr h1.2.1 h2.2.1
  rw [steps,← h1.1,← h2.1]
  exact ⟨fun h4 => (he.1 (hg.mpr h4)).trans hl,fun h4 => (he.2 (hg.not.mpr h4)).trans hl⟩

end Wits.Gaussian.Local.Location
