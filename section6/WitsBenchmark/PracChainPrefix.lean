/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainCharges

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

set_option maxRecDepth 6000
variable {A : Prices} {D : ℝ → ℝ}

theorem funds (hl : linked A.program S V) (hp : Payments A.program S h t V D) (ha : a ∈ S) :
    money (initialCost A.program S V a)+outShare h a (V a) ≤
      through S h t (hi (V a))+partialError S D a := by
  suffices ∀ n : ℕ, ∀ a ∈ S, (V a).coord.val=n →
      money (initialCost A.program S V a)+outShare h a (V a) ≤
        through S h t (hi (V a))+partialError S D a from this _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hn
    have hv := hp.single _ hz
    have he := block_equal (S:=S) (h:=h) (t:=t) (V z)
    cases hprev : predC S z with
    | none =>
      rw [initial hz hprev,money_add,error_first hz hprev]
      have hb := hp.left _ hz hprev
      rw [first_equal] at hb
      linarith only [hv,he,hb]
    | some x =>
      have hc := prev_link hz hprev
      have hlink : legal (V x) (V z) := hl x z hc
      have ht := ih _ (hn ▸ goes_up hlink) _ hc.1 rfl
      have hg := gap_equal (S:=S) (h:=h) (t:=t) hlink
      rw [increase hc,money_add,money_add,error_next hc]
      linarith only [hv,he,ht,hg,hp.next _ _ hc]

theorem total_paid (hl : linked A.program S V) (hp : Payments A.program S h t V D) :
    money (lengthCost A.program S V) ≤ total Numbers.window scaled (quotes S h) t + ∑ x ∈ S, D x := by
  by_cases hn : S.Nonempty
  · let z := S.max' hn
    have hz : z ∈ S := Finset.max'_mem _ _
    have ht : ∀ x ∈ S, x ≤ z := fun _ hx => Finset.le_max' _ _ hx
    have he := ends_here.mpr ht
    have hb := funds hl hp hz
    rw [partialError,Finset.filter_true_of_mem ht] at hb
    have hr := hp.right _ hz he
    rw [finish_cost hz he,money_add]
    linarith only [hb,hr,final_equal (S:=S) (h:=h) (t:=t) (V z)]
  have hx := Finset.not_nonempty_iff_eq_empty.mp hn
  have hh := hp.vacant hx
  rw [lengthCost,dif_neg hn,hx,Finset.sum_empty,add_zero]
  rwa [hx] at hh

end Wits.Gaussian.Local.Chain
