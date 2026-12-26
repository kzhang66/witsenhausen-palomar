/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main85Cover

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3200000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T : ℝ → ℝ} {x a y b z : ℝ}

theorem trace_enclosure (ht : T ∈ p.canonical) (w : AtSwitch p S T x a y b z) :
    T y-leftSignal T y ∈ Ioo (5.932:ℝ) 7.222 := by
  have hj := w.junction
  have f := inverse_fixed ht hj.pair.1 (hj.lower a ⟨le_rfl,hj.cut.1⟩)
  have g := inverse_fixed ht hj.pair.2.1 (hj.higher b ⟨hj.cut.2,le_rfl⟩)
  have l := w.leftArc.growth a y w.leftArc.order.1.le w.leftArc.order.2 le_rfl
  have r := w.rightArc.growth y b le_rfl w.rightArc.order.1 w.rightArc.order.2.le
  rw [w.leftArc.endpoints.2,w.rightArc.endpoints.1]
  rw [f] at l
  rw [g] at r
  exact ⟨by linarith only [hj.close.2.2.1,l.2,r.2],by linarith only [hj.close.2.2.2,l.1,r.1]⟩

theorem flip_mean (S : ℝ → ℝ) (hxy : x < y) :
    arcMean classical (Remote.flipLaw S) x y = -arcMean classical S (-y) (-x) := by
  unfold arcMean
  rw [Width.normalized hxy,Width.normalized (neg_lt_neg hxy),Width.q_reflected,
    Width.q_reflected (f:=fun _ => 1),
    show Remote.flipLaw S = fun t => (-1:ℝ)*S (-t) by funext t;simp [Remote.flipLaw],
    Width.qmul,neg_one_mul,neg_div]

theorem flip_box {m n : ℝ} (h : MeanBox y m n) : MeanBox (-y) (-n) (-m) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [neg_sub_neg]; exact h.gap
  · rw [show -y-(-n + -m)/2 = -(y-(m+n)/2) by ring,abs_neg]
    exact h.offset
  · rw [neg_sub_neg]; exact h.right
  rw [neg_sub_neg]; exact h.left

/-- Consecutive jumps are defined using all modifications on null sets. -/
structure Neighbors85 (S : ℝ → ℝ) (x y z : ℝ) : Prop where
  left : y-x ∈ Ioo (4.85:ℝ) 8.15
  right : z-y ∈ Ioo (4.85:ℝ) 8.15
  prev : Irremovable classical S x
  jump : Irremovable classical S y
  nextCut : Irremovable classical S z
  leftClear : ∀ t ∈ Ioo x y, ¬ Irremovable classical S t
  rightClear : ∀ t ∈ Ioo y z, ¬ Irremovable classical S t

theorem reflected_neighbors (w : Neighbors85 (Remote.flipLaw S) x y z) :
    Neighbors85 S (-z) (-y) (-x) := by
  have aux {t : ℝ} (h : Irremovable classical (Remote.flipLaw S) t) :
      Irremovable classical S (-t) := by
    have h' := reverse_irremovable h
    rwa [show Remote.flipLaw (Remote.flipLaw S) = S by funext t;simp [Remote.flipLaw]] at h'
  refine ⟨by rw [neg_sub_neg];exact w.right,by rw [neg_sub_neg];exact w.left,
    aux w.nextCut,aux w.jump,aux w.prev,?_,?_⟩
  · intro t h hi
    exact w.rightClear (-t) ⟨by linarith only [h.2],by linarith only [h.1]⟩ (reverse_irremovable hi)
  intro t h hi
  exact w.leftClear (-t) ⟨by linarith only [h.2],by linarith only [h.1]⟩ (reverse_irremovable hi)

end Wits.Gaussian.V14.Staircase.Central77
