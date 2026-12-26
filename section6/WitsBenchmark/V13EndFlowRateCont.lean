/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowSpeedBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem motion_point [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (v q z : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => rowII C f p.2 q p.1 z) (t,v) ∧
    ContinuousAt (fun p : ℝ × ℝ => valueII C f p.2 q p.1 z) (t,v) := by
  have hg : ContinuousAt (fun p : ℝ × ℝ => gap C f p.2 q p.1 z) (t,v) := by
    simp only [pair_gap]
    refine ContinuousAt.sub (by fun_prop) ?_
    exact ContinuousAt.comp (g:=Function.uncurry (postAt C f))
      (f:=fun p : ℝ × ℝ => (p.1,p.2+p.1*q+z))
      (continuous_posterior hf hp hs (v+t*q+z)) (by fun_prop)
  have hh : ContinuousAt (fun p : ℝ × ℝ => H C f (p.2+z) q p.1) (t,v) :=
    ContinuousAt.comp (g:=fun p : ℝ × ℝ => H C f p.2 q p.1)
      (f:=fun p : ℝ × ℝ => (p.1,p.2+z)) (velocity_joint hf hp hs q (v+z)) (by fun_prop)
  exact ⟨((continuousAt_const.add (hg.mul continuousAt_const)).mul continuousAt_const).mul hh,
     (hg.mul continuousAt_const).mul hh⟩

theorem motion_both [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (v q : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => ∫ z, rowII C f p.2 q p.1 z) (t,v) ∧
    ContinuousAt (fun p : ℝ × ℝ => ∫ z, valueII C f p.2 q p.1 z) (t,v) := by
  obtain ⟨K,hu⟩ := speed_major hf hp hs hc v q
  constructor
  · refine continuousAt_of_dominated (F:=fun p : ℝ × ℝ => rowII C f p.2 q p.1)
      ?_ ?_ (abs_int K) (.of_forall fun z => (motion_point hf hp hs v q z).1)
    · filter_upwards [hu] with p h
      exact (column_cont hf hp h.1 p.2 q).2.2.1.aestronglyMeasurable
    · filter_upwards [hu] with p h using .of_forall fun z => (h.2 z).1
  · refine continuousAt_of_dominated (F:=fun p : ℝ × ℝ => valueII C f p.2 q p.1)
      ?_ ?_ (abs_int K) (.of_forall fun z => (motion_point hf hp hs v q z).2)
    · filter_upwards [hu] with p h
      exact (column_cont hf hp h.1 p.2 q).2.2.2.aestronglyMeasurable
    · filter_upwards [hu] with p h using .of_forall fun z => (h.2 z).2

end Wits.Gaussian.V13.Flow
