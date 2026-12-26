/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterSelected
public import WitsBenchmark.V14OuterComparison

@[expose] public section

/-! ### V14OuterRays12 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve
variable {p : Parameters} {c : Cut → ℝ} {T : ℝ → ℝ} {x : ℝ}

theorem rays (hx : |x| ≤ phaseA.value) (hc : Moved c x)
    (q : Ray p (leftward T) (-c 3) (-c 2) (-c 1) (-Arc.value 2 x))
    (t : Ray p T (c 9) (c 10) (c 11) (Arc.value 9 x))
    (he : q.Last12 (-Arc.value 0 x) (-c 0)) (he' : t.Last12 (Arc.value 11 x) (c 12))
    (ht : Measurable T) (hm : ∀ i : Cell, 3 ≤ i.val → i.val ≤ 8 →
      Core (laws p c i) T (Arc.value i x)) :
    ∃ l h, Traces p c x l h T := by
  have hs := second_coordinates hx hc
  obtain ⟨a,b,ha,hb₁,hg⟩ := q.last12 he
  obtain ⟨u,v,hu,hv,hg'⟩ := t.last12 he'
  have hcore : ∀ i : Cell, ∃ l h, 3 ≤ i.val → i.val ≤ 8 →
      (∀ᵐ y ∂laws p c i, T y ∈ Icc l h) ∧ h-l ≤ 0.42 ∧
      Arc.value i x-0.57 ≤ l ∧ h ≤ Arc.value i x+0.57 := by
    intro i
    by_cases h : 3 ≤ i.val ∧ i.val ≤ 8
    · obtain ⟨l,h,hh⟩ := (hm i h.1 h.2).band
      exact ⟨l,h,fun _ _ => hh⟩
    exact ⟨0,0,fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)⟩
  choose l h hh using hcore
  let low : Cell → ℝ := ![-b, -q.g q.z, -q.f (-c 2), l 3, l 4, l 5, l 6, l 7, l 8, t.f (c 9), t.g (c 10), u]
  let high : Cell → ℝ := ![-a, -q.g (-c 2), -q.f (-c 3), h 3, h 4, h 5, h 6, h 7, h 8, t.f (c 10), t.g t.z, v]
  refine ⟨low,high,ht,?_,?_,?_,?_,t.incident (retained12 le_rfl),?_,hg'⟩
  · intro i
    fin_cases i
    · exact ha.left p
    · exact q.penultimate.left p
    · exact q.previous.left p
    · exact (hh 3 (by decide) (by decide)).1
    · exact (hh 4 (by decide) (by decide)).1
    · exact (hh 5 (by decide) (by decide)).1
    · exact (hh 6 (by decide) (by decide)).1
    · exact (hh 7 (by decide) (by decide)).1
    · exact (hh 8 (by decide) (by decide)).1
    · exact t.previous.right p
    · exact t.penultimate.right p
    · exact hu.right p
  · intro i
    fin_cases i
    · change -a - -b ≤ 0.42
      linarith only [hb₁]
    · change -q.g (-c 2) - -q.g q.z ≤ 0.42
      linarith only [q.width]
    · change -q.f (-c 3) - -q.f (-c 2) ≤ 0.42
      linarith only [q.narrow]
    · exact (hh 3 (by decide) (by decide)).2.1
    · exact (hh 4 (by decide) (by decide)).2.1
    · exact (hh 5 (by decide) (by decide)).2.1
    · exact (hh 6 (by decide) (by decide)).2.1
    · exact (hh 7 (by decide) (by decide)).2.1
    · exact (hh 8 (by decide) (by decide)).2.1
    · exact t.narrow
    · exact t.width
    · exact hv
  · intro i h₁ h₂
    fin_cases i
    · exact False.elim (by nlinarith)
    · exact False.elim (by grind)
    · change Arc.value 2 x-0.57 ≤ -q.f (-c 2) ∧ -q.f (-c 3) ≤ Arc.value 2 x+0.57
      constructor <;> linarith only [q.close.1,q.close.2]
    · exact (hh 3 (by decide) (by decide)).2.2
    · exact (hh 4 (by decide) (by decide)).2.2
    · exact (hh 5 (by decide) (by decide)).2.2
    · exact (hh 6 (by decide) (by decide)).2.2
    · exact (hh 7 (by decide) (by decide)).2.2
    · exact (hh 8 (by decide) (by decide)).2.2
    · exact t.close
    · exact False.elim (by norm_num at h₁ h₂)
    · exact False.elim (by norm_num at h₁ h₂)
  · change Incident p (-c 2) (- -q.f (-c 2)) (- -q.g (-c 2)) 7.18
    rw [neg_neg,neg_neg];exact q.incident (retained12 le_rfl)
  · change -a ≤ Arc.value 0 x ∨ 7.35 ≤ -q.g q.z - -a
    rw [neg_sub_neg]
    exact hg.imp_left (fun h => by linarith only [h])

end Rows.Twelve

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterRays13 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen
variable {p : Parameters} {c : Cut → ℝ} {T : ℝ → ℝ} {A : Cell → ℝ}

theorem rays (hp : p.σ = 5) (hc : Cuts c)
    (q : Ray p (leftward T) (-c 3) (-c 2) (-c 1) (-A 2))
    (t : Ray p T (c 10) (c 11) (c 12) (A 10))
    (he : q.Last13 (-A 0) (-c 0)) (he' : t.Last13 (A 12) (c 13))
    (ht : Measurable T) (hm : ∀ i : Cell, 3 ≤ i.val → i.val ≤ 9 →
      Core (laws p c i) T (A i)) :
    ∃ l h, Traces p c A l h T := by
  have hs := second_coordinates hc
  have hb := final_coordinates hc
  obtain ⟨a,b,ha,hb₁,hg⟩ := q.last13 he hp hs.1 hb.1
  obtain ⟨u,v,hu,hv,hg'⟩ := t.last13 he' hp hs.2 hb.2
  have hcore : ∀ i : Cell, ∃ l h, 3 ≤ i.val → i.val ≤ 9 →
      (∀ᵐ y ∂laws p c i, T y ∈ Icc l h) ∧ h-l ≤ 0.42 ∧
      A i-0.57 ≤ l ∧ h ≤ A i+0.57 := by
    intro i
    by_cases h : 3 ≤ i.val ∧ i.val ≤ 9
    · obtain ⟨l,h,hh⟩ := (hm i h.1 h.2).band
      exact ⟨l,h,fun _ _ => hh⟩
    exact ⟨0,0,fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)⟩
  choose l h hh using hcore
  let low : Cell → ℝ := ![-b, -q.g q.z, -q.f (-c 2), l 3, l 4, l 5, l 6, l 7, l 8, l 9, t.f (c 10), t.g (c 11), u]
  let high : Cell → ℝ := ![-a, -q.g (-c 2), -q.f (-c 3), h 3, h 4, h 5, h 6, h 7, h 8, h 9, t.f (c 11), t.g t.z, v]
  refine ⟨low,high,ht,?_,?_,?_,?_,t.incident (retained13 hs.2 le_rfl),?_,hg'⟩
  · intro i
    fin_cases i
    · exact ha.left p
    · exact q.penultimate.left p
    · exact q.previous.left p
    · exact (hh 3 (by decide) (by decide)).1
    · exact (hh 4 (by decide) (by decide)).1
    · exact (hh 5 (by decide) (by decide)).1
    · exact (hh 6 (by decide) (by decide)).1
    · exact (hh 7 (by decide) (by decide)).1
    · exact (hh 8 (by decide) (by decide)).1
    · exact (hh 9 (by decide) (by decide)).1
    · exact t.previous.right p
    · exact t.penultimate.right p
    · exact hu.right p
  · intro i
    fin_cases i
    · change -a - -b ≤ 0.52
      linarith only [hb₁]
    · change -q.g (-c 2) - -q.g q.z ≤ 0.42
      linarith only [q.width]
    · change -q.f (-c 3) - -q.f (-c 2) ≤ 0.42
      linarith only [q.narrow]
    · exact (hh 3 (by decide) (by decide)).2.1
    · exact (hh 4 (by decide) (by decide)).2.1
    · exact (hh 5 (by decide) (by decide)).2.1
    · exact (hh 6 (by decide) (by decide)).2.1
    · exact (hh 7 (by decide) (by decide)).2.1
    · exact (hh 8 (by decide) (by decide)).2.1
    · exact (hh 9 (by decide) (by decide)).2.1
    · exact t.narrow
    · exact t.width
    · exact hv
  · intro i h₁ h₂
    fin_cases i
    · exact False.elim (by nlinarith)
    · exact False.elim (by grind)
    · change A 2-0.57 ≤ -q.f (-c 2) ∧ -q.f (-c 3) ≤ A 2+0.57
      constructor <;> linarith only [q.close.1,q.close.2]
    · exact (hh 3 (by decide) (by decide)).2.2
    · exact (hh 4 (by decide) (by decide)).2.2
    · exact (hh 5 (by decide) (by decide)).2.2
    · exact (hh 6 (by decide) (by decide)).2.2
    · exact (hh 7 (by decide) (by decide)).2.2
    · exact (hh 8 (by decide) (by decide)).2.2
    · exact (hh 9 (by decide) (by decide)).2.2
    · exact t.close
    · exact False.elim (by norm_num at h₁ h₂)
    · exact False.elim (by norm_num at h₁ h₂)
  · change Incident p (-c 2) (- -q.f (-c 2)) (- -q.g (-c 2)) 7.84
    rw [neg_neg,neg_neg];exact q.incident (retained13 hs.1 le_rfl)
  · change -a ≤ A 0 ∨ TailGap p (-c 2) (-c 1) (-q.g q.z - -a)
    rw [neg_sub_neg]
    exact hg.imp_left (fun h => by linarith only [h])

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
end
end
