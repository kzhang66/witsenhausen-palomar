/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterFamily13

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen
variable {P : Cell → Polynomial} {t : ℝ} {a c : Cut → ℝ}
    {p : Parameters} {l h : Cell → ℝ} {T : ℝ → ℝ}

def interval (P : Cell → Polynomial) (t : ℝ) (a c : Cut → ℝ) (l h : Cell → ℝ) (i : Cell) :
    Window :=
  ⟨centers P t i + shift c a i - 0.17,centers P t i + shift c a i + 0.17,l i,h i⟩

structure Candidate (p : Parameters) (c : Cut → ℝ) (u l h : Cell → ℝ) (T : ℝ → ℝ) : Prop where
  measurable : Measurable T
  range : ∀ i, ∀ᵐ x ∂laws p c i, T x ∈ Icc (l i) (h i)
  width : ∀ i, h i-l i ≤ if i = 0 ∨ i = 12 then 0.52 else 0.42
  inner : ∀ i : Cell, 2 ≤ i.val → i.val ≤ 10 → u i-0.57 ≤ l i ∧ h i ≤ u i+0.57
  second : 7.40 ≤ l 2-h 1 ∧ 7.40 ≤ l 11-h 10
  first : 7.40 ≤ l 1-h 0 ∧ 7.40 ≤ l 12-h 11
  left : 7.80 ≤ l 1-h 0 ∨ weights (laws p c) 1 / weights (laws p c) 0 ≤ 280100
  right : 7.80 ≤ l 12-h 11 ∨ weights (laws p c) 11 / weights (laws p c) 12 ≤ 280100

theorem envelope (hf : Family P t a) (hc : Moved c a) (i : Fin 12) :
    pick (adjacent i) ≤ (centers P t i.succ + shift c a i.succ - 0.17) -
      (centers P t i.castSucc + shift c a i.castSucc + 0.17) := by
  have hs := (abs_lt.mp (shift_step hc i)).1
  have out := hf.outer
  by_cases hi : 2 ≤ i.val ∧ i.val ≤ 9
  · linarith only [hs,hf.gaps i hi.1 hi.2]
  have he : i = 0 ∨ i = 1 ∨ i = 10 ∨ i = 11 := by omega
  have hm : pick (adjacent i) = 7.40 := by
    have hv : adjacent i = 740 := by
      rcases he with rfl|rfl|rfl|rfl <;> decide
    rw [hv];norm_num [pick]
  rw [hm]
  have hu : 8.07 < centers P t i.succ - centers P t i.castSucc := by
    rcases he with rfl|rfl|rfl|rfl
    · exact lt_trans (by norm_num : (8.07:ℝ) < 8.65) out.1.1
    · exact out.2.1
    · exact out.2.2
    · exact lt_trans (by norm_num : (8.07:ℝ) < 8.65) out.1.2
  linarith only [hs,hu]

theorem final_gap (hf : Family P t a) (hs : Candidate p c (centers P t) l h T)
    (i : Fin 12) : pick (adjacent i) ≤ l i.succ - h i.castSucc := by
  by_cases hi : 2 ≤ i.val ∧ i.val ≤ 9
  · have hl := (hs.inner i.succ (show 2 ≤ i.val+1 by omega) (show i.val+1 ≤ 10 by omega)).1
    have hh := (hs.inner i.castSucc hi.1 (show i.val ≤ 10 by omega)).2
    linarith only [hf.gaps i hi.1 hi.2,hl,hh]
  have he : i = 0 ∨ i = 1 ∨ i = 10 ∨ i = 11 := by omega
  have hm : pick (adjacent i) = 7.40 := by
    have hv : adjacent i = 740 := by
      rcases he with rfl|rfl|rfl|rfl <;> decide
    rw [hv];norm_num [pick]
  rw [hm]
  rcases he with rfl|rfl|rfl|rfl
  · exact hs.first.1
  · exact hs.second.1
  · exact hs.second.2
  · exact hs.first.2

theorem terminal_side (hf : Family P t a) (hc : Moved c a)
    (hs : Candidate p c (centers P t) l h T) :
    terminal p c (interval P t a c l h) := by
  constructor
  · refine hs.left.imp_left (fun he => ⟨?_,he⟩)
    change 7.80 ≤ (centers P t 1 + shift c a 1 - 0.17) - (centers P t 0 + shift c a 0 + 0.17)
    have hh : |shift c a 1 - shift c a 0| < 0.29 := shift_step hc 0
    linarith only [(abs_lt.mp hh).1,hf.outer.1.1]
  · refine hs.right.imp_left (fun he => ⟨?_,he⟩)
    change 7.80 ≤ (centers P t 12 + shift c a 12 - 0.17) - (centers P t 11 + shift c a 11 + 0.17)
    have hh : |shift c a 12 - shift c a 11| < 0.29 := shift_step hc 11
    linarith only [(abs_lt.mp hh).1,hf.outer.1.2]

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
