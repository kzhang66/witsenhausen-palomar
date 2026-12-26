/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterSupports12
public import WitsBenchmark.V14OuterTables12

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve

variable {c : Cut → ℝ} {x : ℝ} {l h : Cell → ℝ} {p : Parameters} {T : ℝ → ℝ}
    {f : Frame} {s : Bool}

structure Candidate (p : Parameters) (c : Cut → ℝ) (x : ℝ)
    (l h : Cell → ℝ) (T : ℝ → ℝ) : Prop where
  measurable : Measurable T
  range : ∀ i, ∀ᵐ z ∂laws p c i, T z ∈ Icc (l i) (h i)
  width : ∀ i, h i - l i ≤ 0.42
  inner : ∀ i : Cell, 2 ≤ i.val → i.val ≤ 9 →
    Arc.value i x-0.57 ≤ l i ∧ h i ≤ Arc.value i x+0.57
  second : 6.78 ≤ l 2-h 1 ∧ 6.78 ≤ l 10-h 9
  left : 7.35 ≤ l 1-h 0 ∨ (h 0 ≤ Arc.value 0 x ∧ c 2-4.57 ≤ l 1)
  right : 7.35 ≤ l 11-h 10 ∨ (Arc.value 11 x ≤ l 11 ∧ h 10 ≤ c 10+4.57)

theorem clearance (ht : |x| ≤ phaseA.value) (hs : Side s x) (hf : PhaseTests s f)
    (k : Edge) :
    pick (f.gaps k) + (debit k:ℝ)/100 < Arc.value k.succ x - Arc.value k.castSucc x := by
  refine lt_of_eq_of_lt ?_ (signed_lower ht hs (hf.2.1 k))
  unfold pick
  push_cast
  ring

theorem end_case (ht : |x| ≤ phaseA.value) (hs : Side s x) (hf : PhaseTests s f)
    (hc : Moved c x) (ha : Assessed f) (hp : Candidate p c x l h T) :
    pick (f.gaps 0) ≤ l 1-h 0 ∧ pick (f.gaps 10) ≤ l 11-h 10 := by
  have hu := ha.geometry.2.2.2.2.2.2
  have hb : ∀ k : Edge, f.gaps k ≤ 735 → pick (f.gaps k) ≤ 7.35 := by
    intro k hk
    have he : (f.gaps k:ℝ) ≤ 735 := by exact_mod_cast hk
    unfold pick
    linarith
  constructor
  · rcases hp.left with H|⟨H,G⟩
    · exact (hb 0 hu.1).trans H
    have hh := signed_lower ht hs hf.2.2.1
    have hr := (abs_le.mp (moved_le hc 2)).1
    unfold Arc.value Arc.constant at H
    unfold Arc.location at hr
    unfold Arc.constant at hh
    push_cast at hh
    unfold pick
    linarith only [hh,hr,H,G]
  · rcases hp.right with H|⟨H,G⟩
    · exact (hb 10 hu.2).trans H
    have hh := signed_lower ht hs hf.2.2.2
    have hr := (abs_le.mp (moved_le hc 10)).2
    unfold Arc.value Arc.constant at H
    unfold Arc.location at hr
    unfold Arc.constant at hh
    push_cast at hh
    unfold pick
    linarith only [hh,hr,H,G]

theorem final_gap (ht : |x| ≤ phaseA.value) (hs : Side s x) (hf : PhaseTests s f)
    (hc : Moved c x) (ha : Assessed f) (hp : Candidate p c x l h T)
    (k : Edge) : pick (f.gaps k) ≤ l k.succ-h k.castSucc := by
  by_cases hk : 2 ≤ k.val ∧ k.val ≤ 8
  · have hl := (hp.inner k.succ (show 2 ≤ k.val+1 by omega) (show k.val+1 ≤ 9 by omega)).1
    have hh := (hp.inner k.castSucc hk.1 (show k.val ≤ 9 by omega)).2
    have hd := clearance ht hs hf k
    have he : debit k = 114 := (show ∀ j : Edge, 2 ≤ j.val ∧ j.val ≤ 8 → debit j = 114 by decide) k hk
    rw [he] at hd
    push_cast at hd
    linarith only [hl,hh,hd]
  have he : k = 0 ∨ k = 1 ∨ k = 9 ∨ k = 10 :=
    (show ∀ j : Edge, ¬(2 ≤ j.val ∧ j.val ≤ 8) → j = 0 ∨ j = 1 ∨ j = 9 ∨ j = 10 by decide) k hk
  have hb (i : Edge) (h₀ : i ≠ 0) (h₁ : i ≠ 10) : pick (f.gaps i) ≤ 6.78 := by
    have hv := (ha.geometry.2.2.2.2.2.1 i).resolve_right (not_or.mpr ⟨h₀,h₁⟩)
    have hh : (f.gaps i:ℝ) ≤ 678 := by exact_mod_cast hv
    unfold pick
    linarith
  rcases he with rfl|rfl|rfl|rfl
  · exact (end_case ht hs hf hc ha hp).1
  · exact (hb 1 (by decide) (by decide)).trans hp.second.1
  · exact (hb 9 (by decide) (by decide)).trans hp.second.2
  · exact (end_case ht hs hf hc ha hp).2

end Rows.Twelve

end Wits.Gaussian.V14.Outer
