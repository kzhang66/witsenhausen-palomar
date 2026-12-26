/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainFees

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

def remaining (P : Program) (S : Finset ℝ) (V : ℝ → Vertex) (a : ℝ) :=
  lengthCost P S V - initialCost P S V a + P.price (V a)

theorem prefix_real (hl : linked P S V) (ha : a ∈ S) :
    P.Path (V a) (initialCost P S V a) := by
  suffices ∀ n : ℕ, ∀ a ∈ S, (V a).coord.val=n → P.Path (V a) (initialCost P S V a) from
    this _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hn
    cases hp : predC S z with
    | none =>
      rw [initial hz hp]
      exact .start _
    | some x =>
      have he := prev_link hz hp
      have hv := hl x z he
      rw [increase he]
      exact .step (ih _ (hn ▸ P.increasing _ _ hv) _ he.1 rfl) hv

theorem suffix_real (hl : linked P S V) (ha : a ∈ S) :
    Tail P (V a) (remaining P S V a) := by
  suffices ∀ n : ℕ, ∀ a ∈ S, 1200-(V a).coord.val=n → Tail P (V a) (remaining P S V a) from
    this _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx hn
    cases hp : succC S x with
    | none =>
      rw [remaining,finish_cost hx hp,add_sub_cancel_left,add_comm]
      exact .final _
    | some z =>
      have he := next_link hx hp
      have hv := hl x z he
      have ht : 1200-(V z).coord.val < n := by have := P.increasing _ _ hv;omega
      have hr : remaining P S V x = P.price (V x)+(P.between (V x) (V z)+remaining P S V z) := by
        rw [remaining,remaining,increase he];ring
      rw [hr]
      exact .step hv (ih _ ht z he.2.1 rfl)

theorem joined (hl : linked P S V) : P.Complete (lengthCost P S V) := by
  by_cases hn : S.Nonempty
  · let z := S.max' hn
    have hz : z ∈ S := Finset.max'_mem _ _
    have hh : succC S z=none := ends_here.mpr (fun _ hy => Finset.le_max' _ _ hy)
    exact .inr ⟨_,_,prefix_real hl hz,finish_cost hz hh⟩
  exact .inl (dif_neg hn)

theorem all_marks (hl : linked P S V) (hv : ∀ x ∈ S, records (V x) x (f x) t) :
    Traced S f P t (lengthCost P S V) := by
  by_cases hn : S.Nonempty
  · have hx := Finset.min'_mem S hn
    have hz := Finset.max'_mem S hn
    have he : predC S (S.min' hn)=none := starts_here.mpr (fun _ hy => Finset.min'_le _ _ hy)
    have hf : succC S (S.max' hn)=none := ends_here.mpr (fun _ hy => Finset.le_max' _ _ hy)
    constructor
    · intro u hu
      exact ⟨_,hv _ hu,_,_,prefix_real hl hu,suffix_real hl hu,by rw [remaining];ring⟩
    · intro a z hc
      exact ⟨_,_,hv _ hc.1,hv _ hc.2.1,hl _ _ hc,_,_,prefix_real hl hc.1,
        suffix_real hl hc.2.1,by rw [remaining,increase hc];ring⟩
    · right
      exact ⟨_,hx,_,_,hv _ hx,suffix_real hl hx,by rw [remaining,initial hx he];ring⟩
    right
    exact ⟨_,hz,_,_,hv _ hz,prefix_real hl hz,finish_cost hz hf⟩
  exact ⟨fun _ ha => (hn ⟨_,ha⟩).elim,fun _ _ he => (hn ⟨_,he.1⟩).elim,
    .inl (dif_neg hn),.inl (dif_neg hn)⟩

end Wits.Gaussian.Local.Chain
