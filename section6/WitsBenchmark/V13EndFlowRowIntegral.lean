/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowRowBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem integral_derivs [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (v q : ℝ) :
    HasDerivAt (fun a => ∫ z, rowI C f v q a z) (-(∫ z, rowII C f v q t z)) t ∧
    HasDerivAt (fun a => ∫ z, valueI C f v q a z) (-2*(∫ z, valueII C f v q t z)) t := by
  obtain ⟨K,δ,hd,hh⟩ := uniform_row hf hp hs hc v q
  have hj := (hh t (Metric.mem_ball_self hd)).2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := column_cont hf hp hs v q
  have hu := abs_int K
  constructor
  · rw [←integral_neg]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=rowI C f v q) (F':=fun a z => -rowII C f v q a z) (x₀:=t) (Metric.ball_mem_nhds _ hd) ?_
      (hu.mono' h₁.aestronglyMeasurable (.of_forall fun z => (hj z).1))
      h₃.neg.aestronglyMeasurable ?_ hu ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hd] with a ha
      exact (column_cont hf hp (hh a ha).1 v q).1.aestronglyMeasurable
    · exact .of_forall fun z a ha => ((hh a ha).2 z).2.2.1
    · exact .of_forall fun z a ha => (integrand_derivs hf hp (hh a ha).1 v q z).1
  · rw [←integral_const_mul]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=valueI C f v q) (F':=fun a z => -2*valueII C f v q a z) (x₀:=t) (Metric.ball_mem_nhds _ hd) ?_
      (hu.mono' h₂.aestronglyMeasurable (.of_forall fun z => (hj z).2.1))
      (continuous_const.mul h₄).aestronglyMeasurable ?_ hu ?_).2
    · filter_upwards [Metric.ball_mem_nhds t hd] with a ha
      exact (column_cont hf hp (hh a ha).1 v q).2.1.aestronglyMeasurable
    · exact .of_forall fun z a ha => ((hh a ha).2 z).2.2.2
    · exact .of_forall fun z a ha => (integrand_derivs hf hp (hh a ha).1 v q z).2

end Wits.Gaussian.V13.Flow
