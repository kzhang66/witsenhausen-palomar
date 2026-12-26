/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeJointTrim
public import WitsBenchmark.V14BridgeJointCharges_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
set_option maxRecDepth 22000
set_option maxHeartbeats 8600000
variable {T h : ℝ → ℝ} {θ x : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open Allocation SplitTotals

/-- Data before either stopping comparison. The first-row policy and
    the baseline ordering will be proved from global optimality. -/
structure Earlier (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) (u : Bool → ℝ) : Prop where
  phaseBox : |θ-pinned| ≤ 0.00026
  layout : Moved c (refcut θ)
  centralCells : ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 →
    Outer.Rows.Core (laws classical c i) T (fixedCenter θ i)
  sides : ∀ s, Nonempty (Active classical (orient s T) (orient s (classical.fit T))
    (fourth s c) (previous s c) (position s c) (outgoing s θ) (u s))
  phaseCost : benchmark - 4.324e-23 + 1e-7*(θ-pinned)^2 ≤ rowValue classical θ
  bound47 : gramBound classical T θ c 47
  bound485 : gramBound classical T θ c 48.5

def Earlier.region (a : Earlier T θ c u) (ht : T ∈ classical.canonical) :
    Region classical T (classical.fit T) θ benchmark c u :=
  ⟨Remote.canonical_policy ht,rfl,by change ((1:ℝ)/5)^2 = 0.04; norm_num,
    a.phaseBox,a.layout,a.centralCells,fun s => Classical.choice (a.sides s),
    (sub_pos.mp eq_6_4_left).le,a.phaseCost⟩

theorem earlier_price (a : Earlier T θ c u) (ht : T ∈ classical.canonical) :
    Reach.budget θ (moves θ c) (trimmed T θ (moves θ c)) :=
  price (a.region ht) a.bound47 a.bound485

structure LocalData (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) (u : Bool → ℝ) : Prop where
  start : Earlier T θ c u
  regular : Middle T c
  old : ∀ s r w, Exit (orient s T) (classical.fit (orient s T)) (position s c) (u s) r w →
    Incumbent (classical.fit (orient s T))
  distant : ∀ s r w, Exit (orient s T) (classical.fit (orient s T)) (position s c) (u s) r w →
    52.63 < w → 3.23 < w-r → w-r < 4.9 → BandBounds (classical.fit (orient s T)) r w

theorem enter (a : LocalData T θ c u) (ht : T ∈ classical.canonical) :
    Entry T θ (moves θ c) (u false) (u true) := by
  obtain ⟨h₀,h₇,h₁⟩ := immobile a.start.layout
  let b := a.start.region ht
  refine ⟨h₀,h₇,h₁,earlier_price a.start ht,slopes b a.regular,?_,?_⟩
  · rw [hi,reroute]
    exact ⟨seeds b a.start.bound47 false,a.old false,a.distant false⟩
  rw [lo,reroute]
  exact ⟨seeds b a.start.bound47 true,a.old true,a.distant true⟩


structure Comparisons (T : ℝ → ℝ) (θ : ℝ) (c : Fin 14 → ℝ) (u : Bool → ℝ) : Prop where
  localData : LocalData T θ c u
  nodes : allInclusions θ (moves θ c)
  first : radius T θ (moves θ c) ≤ 4.276e-11 → TwoPass.comparisons T row1
  second : radius T θ (moves θ c) ≤ 3.263e-12 → TwoPass.comparisons T row2

theorem witness (a : Comparisons T θ c u) (ht : T ∈ classical.canonical) :
    Witness T θ (moves θ c) :=
  ⟨⟨_,_,enter a.localData ht⟩,a.nodes,a.first,a.second⟩

def Cover :=
  ∀ S ∈ classical.canonical, ∃ T ∈ classical.canonical,
    (S =ᵐ[classical.source] T ∨ S =ᵐ[classical.source] flipLaw T) ∧
    ∃ θ c u, Comparisons T θ c u

theorem covers (h : Cover) : Global := by
  intro S hS
  obtain ⟨A,hA,he,t,c,w,ha⟩ := h S hS
  exact ⟨A,hA,he,t,moves t c,witness ha hA⟩


end Wits.Gaussian.V14.Inward.Reach.Joint
