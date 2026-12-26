/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainRank
public import WitsBenchmark.PracChainCollision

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

def labelAt (S : Finset ℝ) (h : ℝ → ℝ) (t : ℝ) (x : ℝ) (v : Vertex) :=
  coord v=index x t ∧ Encoded h x (predC S x) (succC S x) t v.kind

def labeled (S : Finset ℝ) (h : ℝ → ℝ) (t : ℝ) (V : ℝ → Vertex) :=
  ∀ x ∈ S, labelAt S h t x (V x)

theorem actual_street (hS : CompleteCenters S (R h)) (ha : a ∈ S) :
    Street h a (predC S a) (succC S a) := by
  constructor
  · cases he : predC S a with
    | none => trivial
    | some y =>
      have hu := prev_link ha he
      exact ⟨((hS y).mp hu.1).1,hu.2.2.1.ne⟩
  · cases he : succC S a with
    | none => trivial
    | some y =>
      have hu := next_link ha he
      exact ⟨((hS y).mp hu.2.1).1,hu.2.2.1.ne'⟩
  · exact fun _ he => (prev_link ha he).2.2.1
  exact fun _ he => (next_link ha he).2.2.1

theorem has_labels (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h)) (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ V, labeled S h t V := by
  have he (x : ℝ) : ∃ v, x ∈ S → labelAt S h t x v := by
    by_cases hx : x ∈ S
    · obtain ⟨v,h1,h2⟩ := vertex_state hc hm hb hh ((hS _).mp hx) ht (actual_street hS hx)
      exact ⟨v,fun _ => ⟨by rw [coord,h1];ring,h2⟩⟩
    exact ⟨⟨0,.coarse 0⟩,fun hp => (hx hp).elim⟩
  choose V hV using he
  exact ⟨V,hV⟩

theorem label_info (hv : labelAt S h t a v) : records v a (R h a) t := by
  rcases v with ⟨i,s⟩
  refine ⟨hv.1,?_,?_⟩
  · cases s with
    | fine l r => exact ⟨fun _ => hv.2.1,fun _ => ⟨_,_,rfl⟩⟩
    | coarse j =>
      have hh : 0.16 ≤ R h a := hv.2.1
      simp [green,not_lt.mpr hh]
  intro n hn hu
  have hv' : (n:ℤ) ≤ ⌊100*R h a⌋ := Int.le_floor.mpr (by push_cast;linarith)
  cases s with
  | coarse j =>
    have he : ⌊100*R h a⌋=(j.val:ℤ)+16 := hv.2.2
    exact ⟨j,rfl,by omega⟩
  | fine l r =>
    have h1 : R h a < 0.16 := hv.2.1
    have h2 : (16:ℝ) ≤ n := by exact_mod_cast hn
    linarith

end Wits.Gaussian.Local.Chain
