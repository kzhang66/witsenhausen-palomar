/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRaySeat

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

def takes (h : ℝ → ℝ) (a z x : ℝ) : Prop :=
  bid h a x ≤ spare h a z x ∧ bid h a x ≤ bid h z x ∧ (a < z ∨ bid h a x < bid h z x)

theorem unique_taker (hx : takes h a z x) : ¬ takes h z a x := by
  intro hy
  rcases hx.2.2 with hx'|hx'
  · rcases hy.2.2 with hy'|hy'
    · exact lt_asymm hx' hy'
    exact not_le_of_gt hy' hx.2.1
  exact not_le_of_gt hx' hy.2.1

theorem nobody (hne : a ≠ z) (hx : ¬ takes h a z x) (hy : ¬ takes h z a x) :
    spare h a z x < bid h a x ∧ spare h a z x < bid h z x := by
  rw [takes,spare_comm h z a x] at hy
  unfold takes at hx
  rcases lt_trichotomy (bid h a x) (bid h z x) with ht|ht|ht
  · have hv := lt_of_not_ge fun hg => hx ⟨hg,ht.le,.inr ht⟩
    exact ⟨hv,hv.trans ht⟩
  · rcases lt_or_gt_of_ne hne with hn|hn
    · have hv := lt_of_not_ge fun hg => hx ⟨hg,ht.le,.inl hn⟩
      exact ⟨hv,hv.trans_eq ht⟩
    have hv := lt_of_not_ge fun hg => hy ⟨hg,ht.ge,.inl hn⟩
    exact ⟨hv.trans_eq ht.symm,hv⟩
  have hv := lt_of_not_ge fun hg => hy ⟨hg,ht.le,.inr ht⟩
  exact ⟨hv.trans ht,hv⟩

theorem pair_cost (haz : a ≤ z) (h : ℝ → ℝ) (x : ℝ) :
    betweenCost h a z x = min (min (bid h a x) (bid h z x)) (spare h a z x) := by
  have hu := (spare_bounds h a z x).2
  rw [betweenCost,← spare_agrees h haz x,min_assoc,change_price h z x hu,
    change_price h a x ((min_le_right _ _).trans hu),min_assoc]

theorem taken_price (haz : a ≤ z) (hx : takes h a z x) :
    betweenCost h a z x = bid h a x := by
  rw [pair_cost haz,min_eq_left hx.2.1,min_eq_left hx.1]

theorem taken_price_right (haz : a ≤ z) (hx : takes h z a x) :
    betweenCost h a z x = bid h z x := by
  rw [pair_cost haz,min_eq_right hx.2.1,spare_comm h a z,min_eq_left hx.1]

def selected (h : ℝ → ℝ) (a x : ℝ) :=
  if R h a < 0.16 then roundedG (balance h a) a x else roundedD (bin (R h a)) a x

theorem quote_taken (hw : 0 ≤ balance h a) (hu : bid h a x ≤ 0.45) (hm : bid h a x ≤ m) :
    Quote x m (selected h a x) := by
  unfold selected
  split
  next hG =>
    have hd := g_distance hw hG hu
    rw [bid,if_pos hG,rawG,min_eq_left hd.le] at hm
    exact .inl ⟨_,_,hm,rfl⟩
  next hD =>
    rw [bid,if_neg hD] at hm
    exact .inr (.inl ⟨_,_,hm,rfl⟩)

theorem quote_chosen (h1 : 0 ≤ balance h a) (h2 : 0 ≤ balance h z)
    (haz : a < z) (hm : betweenCost h a z x ≤ m) :
    (takes h a z x ∧ Quote x m (selected h a x)) ∨
    (takes h z a x ∧ Quote x m (selected h z x)) ∨
    (¬takes h a z x ∧ ¬takes h z a x ∧ Quote x m (fun _ => spare h a z x)) := by
  by_cases hx : takes h a z x
  · rw [taken_price haz.le hx] at hm
    exact .inl ⟨hx,quote_taken h1 (hx.1.trans (spare_bounds _ _ _ _).2) hm⟩
  by_cases hy : takes h z a x
  · rw [taken_price_right haz.le hy] at hm
    exact .inr (.inl ⟨hy,quote_taken h2 (hy.1.trans (spare_bounds _ _ _ _).2) hm⟩)
  obtain ⟨ha,hb⟩ := nobody haz.ne hx hy
  rw [pair_cost haz.le,min_eq_right (le_min ha.le hb.le)] at hm
  exact .inr (.inr ⟨hx,hy,constant_quote _ hm⟩)

end Wits.Gaussian.Local.Sites
