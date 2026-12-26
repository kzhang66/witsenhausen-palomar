/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKGradient

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

variable {X : Ω → ℝ} {N K W : ℝ}

theorem gradient_square (h : Data μ U V M) (h' : Data μ (fun x => U x-X x) V N)
    (K : ℝ) : Integrable (fun x => gradient μ X U V K x^2) μ := by
  let f := fun u => ∫ y, riskBase (post μ U V 0) u y
  have hc : Continuous f := by
    have he : f = fun t => ∫ y, riskFirst (post μ U V 0) (variance μ U V 0) t y :=
      funext fun t => (risk_parts (post_growth h 0) (var_growth h 0)
        (observation_derivative h 0) t).symm
    rw [he]
    exact continuous_iff_continuousAt.mpr fun u =>
      (risk_next (post_growth h 0) (var_growth h 0) u).2.continuousAt
  have ht : Data μ U (fun x => U x-X x) (max M N) := by
    refine ⟨h.nonzero,h.size.trans (le_max_left _ _),h.first,h'.first,?_⟩
    filter_upwards [h.bounds,h'.bounds] with x hx hx'
    exact ⟨hx.1.trans (le_max_left _ _),hx'.1.trans (le_max_right _ _)⟩
  exact average_integrable ht (F:=fun p => (K*p.2+f p.1)^2) (by fun_prop)

theorem directional_bound (h : Data μ U V M) (h' : Data μ (fun x => U x-X x) V N)
    (K : ℝ) (hw : 0 ≤ W) (he : W^2 = ∫ x, V x^2 ∂μ) :
    -2*W*Real.sqrt (∫ x, gradient μ X U V K x^2 ∂μ) ≤
      deriv (paymentCost μ X U V K) 0 := by
  obtain ⟨hi,hd⟩ := first_pair h h' K
  have hj : Integrable (fun x => V x^2) μ :=
    average_integrable h (F:=fun p => p.2^2) (by fun_prop)
  have hh := measurable_pair hj (gradient_square h h' K) hi hw he
  rw [hd];linarith only [(abs_le.mp hh).1]

end Wits.Gaussian.V13.FixedPath
