/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainSites
public import WitsBenchmark.PracChainPaths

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

theorem actual_link (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h)) (ht : t ∈ Ico (0:ℝ) 1)
    (hV : labeled S h t V) (hp : Consecutive S a z) : legal (V a) (V z) := by
  obtain ⟨hi,h1⟩ := hV _ hp.1
  obtain ⟨hj,h2⟩ := hV _ hp.2.1
  have ha := ((hS _).mp hp.1).1
  have hz := ((hS _).mp hp.2.1).1
  have he := (true_edge hc hm hb hh ha hz hp.2.2.1 t).1
  simp only [legal,hi,hj]
  refine ⟨he,fun hd => ⟨?_,?_⟩⟩
  · exact (actual_edge hc hm hb hh ha hz hp.2.2.1 h1 h2
      (Int.toNat_of_nonneg (show 0 ≤ index z t-index a t by omega)) (by omega)).2
  have hl := actual_street hS hp.1
  have hr := actual_street hS hp.2.1
  rw [(both_links hp).1] at hr h2
  rw [(both_links hp).2] at hl h1
  exact fits_pair hc hm hb hh ha hz hp.2.2.1 hl hr ht h1 h2 hd

structure Prices where
  start : Vertex → ℤ
  price : Vertex → ℤ
  finish : Vertex → ℤ
  between : Vertex → Vertex → ℤ
  empty : ℤ

def Prices.program (A : Prices) : Program :=
  ⟨A.start,A.price,A.finish,A.between,legal,fun _ _ => goes_up,A.empty⟩

theorem Prices.reversible (A : Prices) (hm : ∀ v, A.price (mirror v)=A.price v)
    (he : ∀ v, A.start (mirror v)=A.finish v)
    (hf : ∀ u v, legal u v → A.between (mirror v) (mirror u)=A.between u v) :
    Reversible A.program := ⟨hm,he,fun _ _ => legal_mirror,hf⟩

theorem every_shift (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h))
    (ht : t ∈ Ico (0:ℝ) 1) (A : Prices) :
    ∃ V, labeled S h t V ∧ A.program.Complete (lengthCost A.program S V) ∧
        Traced S (R h) A.program t (lengthCost A.program S V) := by
  obtain ⟨V,hV⟩ := has_labels hc hm hb hh hS ht
  have hl : linked A.program S V := fun _ _ => actual_link hc hm hb hh hS ht hV
  exact ⟨V,hV,joined hl,all_marks hl (fun _ hx => label_info (hV _ hx))⟩

end Wits.Gaussian.Local.Chain
