/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowRegular_M
public import WitsBenchmark.V13EndFlowUniform

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def estimation (C : ι → Cell) (f : ℝ → ℝ) (a : ℝ) := ∫ y, best C f a y

theorem differentiation [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) :
    Integrable (best C f t) ∧ Integrable (bestChange C f t) ∧
    HasDerivAt (estimation C f) (∫ y, bestChange C f t y) t := by
  obtain ⟨K,δ,hd,hh⟩ := nearby C hf hs
  have ht := hh t (Metric.mem_ball_self hd)
  have hi := ((cap_int K).mul_const K).const_mul (Fintype.card ι:ℝ)
  have hg := (((cap_int K).mul_const K).mul_const 3).const_mul (Fintype.card ι:ℝ)
  obtain ⟨h₁,h₂⟩ := continuous_cost hf hp hs
  have hj := hi.mono' h₁.aestronglyMeasurable (.of_forall fun y => (risk_caps hf hp ht y).1)
  refine ⟨hj,hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=best C f) (F':=bestChange C f) (x₀:=t) (Metric.ball_mem_nhds _ hd) ?_ hj h₂.aestronglyMeasurable ?_ hg ?_⟩
  · filter_upwards [Metric.ball_mem_nhds t hd] with a ha
    exact (continuous_cost hf hp (hh a ha).ordered).1.aestronglyMeasurable
  · exact .of_forall fun y a ha => (risk_caps hf hp (hh a ha) y).2
  · exact .of_forall fun y a ha =>
      best_deriv C hf y a (strictly_positive C hf hp y 0 a (hh a ha).ordered).ne'

end Wits.Gaussian.V13.Flow
