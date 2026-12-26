/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracChainBridge_T

@[expose] public section

/-! ### PracChainBracket -/
section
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

theorem before_iff : predC S x = some a ↔
    a ∈ S ∧ a < x ∧ ∀ y ∈ S, y < x → y ≤ a := by
  constructor
  · intro hp
    unfold predC at hp
    split at hp
    next hn =>
      obtain rfl := Option.some.inj hp
      have hh := Finset.mem_filter.mp (show (earlier S x).max' hn ∈ earlier S x from Finset.max'_mem _ _)
      exact ⟨hh.1,hh.2,fun _ hy hl => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hy,hl⟩)⟩
    cases hp
  rintro ⟨ha,hl,h⟩
  have h1 : a ∈ earlier S x := Finset.mem_filter.mpr ⟨ha,hl⟩
  have h2 : (earlier S x).Nonempty := ⟨a,h1⟩
  rw [predC,dif_pos h2]
  obtain ⟨hy,ht⟩ := Finset.mem_filter.mp (show (earlier S x).max' h2 ∈ earlier S x from Finset.max'_mem _ _)
  exact congrArg some (le_antisymm (h _ hy ht) (Finset.le_max' _ _ h1))

theorem after_iff : succC S x = some z ↔
    z ∈ S ∧ x < z ∧ ∀ y ∈ S, x < y → z ≤ y := by
  constructor
  · intro hp
    unfold succC at hp
    split at hp
    next hn =>
      obtain rfl := Option.some.inj hp
      have hh := Finset.mem_filter.mp (show (later S x).min' hn ∈ later S x from Finset.min'_mem _ _)
      exact ⟨hh.1,hh.2,fun _ hy hl => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy,hl⟩)⟩
    cases hp
  rintro ⟨hz,hl,h⟩
  have h1 : z ∈ later S x := Finset.mem_filter.mpr ⟨hz,hl⟩
  have h2 : (later S x).Nonempty := ⟨z,h1⟩
  rw [succC,dif_pos h2]
  obtain ⟨hy,ht⟩ := Finset.mem_filter.mp (show (later S x).min' h2 ∈ later S x from Finset.min'_mem _ _)
  exact congrArg some (le_antisymm (Finset.min'_le _ _ h1) (h _ hy ht))

theorem in_gap (hc : Consecutive S a z) (h1 : a < x) (h2 : x < z) :
    x ∉ S ∧ predC S x=some a ∧ succC S x=some z := by
  refine ⟨fun hx => not_le.mpr h2 (hc.2.2.2 x hx h1),before_iff.mpr ⟨hc.1,h1,?_⟩,
    after_iff.mpr ⟨hc.2.1,h2,fun y hy hu => hc.2.2.2 y hy (h1.trans hu)⟩⟩
  exact fun y hy hu => le_of_not_gt fun ht => not_le.mpr (hu.trans h2) (hc.2.2.2 y hy ht)

theorem surrounds (hx : x ∉ S) (h1 : predC S x=some a) (h2 : succC S x=some z) :
    Consecutive S a z ∧ x ∈ Icc a z := by
  obtain ⟨ha,hl,hp⟩ := before_iff.mp h1
  obtain ⟨hz,hr,hq⟩ := after_iff.mp h2
  refine ⟨⟨ha,hz,hl.trans hr,fun y hy h => hq y hy ?_⟩,hl.le,hr.le⟩
  exact lt_of_le_of_ne (le_of_not_gt fun hh => (not_le.mpr h (hp _ hy hh))) (by rintro rfl;contradiction)

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainOffers -/
section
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

open scoped Classical

def jointBid (h : ℝ → ℝ) (a z x : ℝ) :=
  if takes h a z x then selected h a x
  else if takes h z a x then selected h z x else fun _ => spare h a z x

def outsideBid (h : ℝ → ℝ) (a x : ℝ) :=
  if bid h a x ≤ restraint h a x then selected h a x else fun _ => restraint h a x

def offer (S : Finset ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  if x ∈ S then selected h x x
  else match predC S x, succC S x with
   | none,none => fun _ => 0.35
   | some a,none => outsideBid h a x
   | none,some z => outsideBid h z x
   | some a,some z => jointBid h a z x

def quotes (S : Finset ℝ) (h : ℝ → ℝ) (i : ℤ) := offer S h (site i)

theorem quote_inside (hw : 0 ≤ balance h a) (hz : 0 ≤ balance h z)
    (haz : a < z) (hh : betweenCost h a z x ≤ m) : Quote x m (jointBid h a z x) := by
  rcases quote_chosen hw hz haz hh with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2,h3⟩
  · rwa [jointBid,if_pos h1]
  · rwa [jointBid,if_neg (unique_taker h1),if_pos h1]
  rwa [jointBid,if_neg h1,if_neg h2]

theorem quote_outside (hw : 0 ≤ balance h a)
    (hh : min (profileAt h a x) (restraint h a x) ≤ m) :
    Quote x m (outsideBid h a x) := by
  rw [change_price h a x (restraint_bounds h a x).2] at hh
  unfold outsideBid
  split
  next hl =>
    rw [min_eq_left hl] at hh
    exact quote_taken hw (hl.trans (restraint_bounds h a x).2) hh
  next hl =>
    rw [min_eq_right (le_of_not_ge hl)] at hh
    exact constant_quote _ hh

end Wits.Gaussian.Local.Chain
end
end
