/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterTraces13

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

structure Traces (p : Parameters) (c : Cut → ℝ) (u l h : Cell → ℝ) (T : ℝ → ℝ) : Prop where
  measurable : Measurable T
  range : ∀ i, ∀ᵐ x ∂laws p c i, T x ∈ Icc (l i) (h i)
  width : ∀ i, h i-l i ≤ if i = 0 ∨ i = 12 then 0.52 else 0.42
  inner : ∀ i : Cell, 2 ≤ i.val → i.val ≤ 10 → u i-0.57 ≤ l i ∧ h i ≤ u i+0.57
  left : Incident p (-c 2) (-l 2) (-h 1) 7.84
  right : Incident p (c 11) (h 10) (l 11) 7.84
  first : h 0 ≤ u 0 ∨ TailGap p (-c 2) (-c 1) (l 1 - h 0)
  last : u 12 ≤ l 12 ∨ TailGap p (c 11) (c 12) (l 12 - h 11)

theorem of_traces (hp : p.σ = 5) (hf : Family P t a) (hc : Moved c a)
    (ht : Traces p c (centers P t) l h T) : Candidate p c (centers P t) l h T := by
  have hd := hf.cuts _ hc
  have hr := second_coordinates hd
  have ha := ht.left.gap13 hp hr.1.1
  have hb := ht.right.gap13 hp hr.2.1
  have hw₁ := ht.width 1
  have hw₂ := ht.width 11
  rw [if_neg (by decide)] at hw₁ hw₂
  have hl : 7.40 ≤ l 1-h 0 ∧
      (7.80 ≤ l 1-h 0 ∨ weights (laws p c) 1 / weights (laws p c) 0 ≤ 280100) := by
    rcases ht.first with h₀|h₀
    · have hx := hc.2.2 2
      rw [coord,show displacement 2 = 350 by decide] at hx
      push_cast at hx
      have he : 7.80 < l 1-h 0 := by linarith only [(abs_le.mp hx).1,h₀,hf.synthetic.1,ha.2,hw₁]
      exact ⟨by linarith only [he],Or.inl he.le⟩
    · exact left_tail hp hd h₀
  have hh : 7.40 ≤ l 12-h 11 ∧
      (7.80 ≤ l 12-h 11 ∨ weights (laws p c) 11 / weights (laws p c) 12 ≤ 280100) := by
    rcases ht.last with h₀|h₀
    · have hx := hc.2.2 11
      rw [coord,show displacement 11 = 350 by decide] at hx
      push_cast at hx
      have he : 7.80 < l 12-h 11 := by linarith only [(abs_le.mp hx).2,h₀,hf.synthetic.2,hb.2,hw₂]
      exact ⟨by linarith only [he],Or.inl he.le⟩
    · exact right_tail hp hd h₀
  exact ⟨ht.measurable,ht.range,ht.width,ht.inner,⟨by linarith only [ha.1],hb.1.le⟩,
    ⟨hl.1,hh.1⟩,hl.2,hh.2⟩

theorem from_traces (hp : p.σ = 5) (hf : Family P t a) (hc : Moved c a)
    (hs : Traces p c (centers P t) l h T) : Curvature p (piecewise P t a c) T :=
  from_family hp hf hc (of_traces hp hf hc hs)

theorem wide_traces {θ : ℝ} (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.12)
    (hc : Moved c (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)))
    (hs : Traces p c (centers Wide13.cells ((θ-3.29462462351828166)/0.16)) l h T) :
    Curvature p (piecewise Wide13.cells ((θ-3.29462462351828166)/0.16)
      (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)) c) T := by
  apply from_traces hp (Wide13.family _) hc hs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
  linarith

theorem local_traces {θ : ℝ} (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.003)
    (hc : Moved c (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)))
    (hs : Traces p c (centers Local13.cells ((θ-3.29462462351828166)/0.004)) l h T) :
    Curvature p (piecewise Local13.cells ((θ-3.29462462351828166)/0.004)
      (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)) c) T := by
  apply from_traces hp (Local13.family _) hc hs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
  linarith

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
