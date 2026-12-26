/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterFold12
public import WitsBenchmark.V14OuterIncident

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve
variable {p : Parameters} {T : ℝ → ℝ} {l h : Cell → ℝ} {c : Cut → ℝ} {x : ℝ}

structure Traces (p : Parameters) (c : Cut → ℝ) (x : ℝ)
    (l h : Cell → ℝ) (T : ℝ → ℝ) : Prop where
  measurable : Measurable T
  range : ∀ i, ∀ᵐ z ∂laws p c i, T z ∈ Icc (l i) (h i)
  width : ∀ i, h i - l i ≤ 0.42
  inner : ∀ i : Cell, 2 ≤ i.val → i.val ≤ 9 →
    Arc.value i x-0.57 ≤ l i ∧ h i ≤ Arc.value i x+0.57
  left : Incident p (-c 2) (-l 2) (-h 1) 7.18
  right : Incident p (c 10) (h 9) (l 10) 7.18
  first : h 0 ≤ Arc.value 0 x ∨ 7.35 ≤ l 1-h 0
  last : Arc.value 11 x ≤ l 11 ∨ 7.35 ≤ l 11-h 10

theorem second_coordinates (hx : |x| ≤ phaseA.value) (hc : Moved c x) :
    -c 2 ∈ Icc (23.5:ℝ) 34.5 ∧ c 10 ∈ Icc (23.5:ℝ) 34.5 := by
  have hm := Arc.outer_cuts hx
  have hl := abs_le.mp (moved_le hc 2)
  have hr := abs_le.mp (moved_le hc 10)
  constructor <;> constructor <;> linarith

theorem of_traces (hp : p.σ = 5) (hx : |x| ≤ phaseA.value) (hc : Moved c x)
    (ht : Traces p c x l h T) : Candidate p c x l h T := by
  have hr := second_coordinates hx hc
  have ha := ht.left.gap12 hp hr.1.1
  have hb := ht.right.gap12 hp hr.2.1
  refine ⟨ht.measurable,ht.range,ht.width,ht.inner,⟨?_,hb.1.le⟩,?_,?_⟩
  · linarith only [ha.1]
  · exact ht.first.symm.imp_right fun hh => ⟨hh,by linarith only [ha.2,ht.width 1]⟩
  · exact ht.last.symm.imp_right fun hh => ⟨hh,by linarith only [hb.2,ht.width 10]⟩

theorem arc_traces {θ : ℝ} (hp : p.σ = 5) (hθ : 0 ≤ θ) (he : θ ≤ 3.356)
    (hc : Moved c (2*θ/3.29462462351828166-1))
    (hs : Traces p c (2*θ/3.29462462351828166-1) l h T) (n : Panel) :
    Curvature p (piecewise n c (2*θ/3.29462462351828166-1)) T :=
  arc hp hθ he hc (of_traces hp (phase_ellipse hθ he) hc hs) n

end Rows.Twelve

end Wits.Gaussian.V14.Outer
