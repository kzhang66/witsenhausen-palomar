/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowInner

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

structure Data (μ : Measure Ω) (U V : Ω → ℝ) (M : ℝ) : Prop where
  nonzero : μ ≠ 0
  size : 1 ≤ M
  first : Measurable U
  second : Measurable V
  bounds : ∀ᵐ x ∂μ, |U x| ≤ M ∧ |V x| ≤ M

def position (U V : Ω → ℝ) (x : Ω) := (U x,V x)
def squareBox (M : ℝ) := Icc (-M) M ×ˢ Icc (-M) M

omit [IsFiniteMeasure μ] in
theorem data_ae (h : Data μ U V M) : ∀ᵐ x ∂μ, position U V x ∈ squareBox M := by
  filter_upwards [h.bounds] with x hx using ⟨abs_le.mp hx.1,abs_le.mp hx.2⟩

theorem average_integrable (h : Data μ U V M) {F : ℝ × ℝ → ℝ} (hf : Continuous F) :
    Integrable (fun x => F (position U V x)) μ := by
  have hc : IsCompact (squareBox M) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have he : Measurable (position U V) := h.first.prodMk h.second
  exact (integrable_const B).mono' (hf.measurable.comp he).aestronglyMeasurable
    ((data_ae h).mono fun x hx => hB _ hx)

theorem average_diff (h : Data μ U V M) {F G : ℝ → ℝ × ℝ → ℝ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ r p, HasDerivAt (fun t => F t p) (G r p) r) (a : ℝ) :
    HasDerivAt (fun t => ∫ x, F t (position U V x) ∂μ) (∫ x, G a (position U V x) ∂μ) a := by
  have hc : IsCompact (Metric.closedBall a 1 ×ˢ squareBox M) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have hi (r : ℝ) := average_integrable h (F:=F r)
    (hf.comp (continuous_const.prodMk continuous_id))
  have hj := average_integrable h (F:=G a) (hg.comp (continuous_const.prodMk continuous_id))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound:=fun _ => B) (F:=fun r x => F r (position U V x))
    (F':=fun r x => G r (position U V x)) (x₀:=a) (Metric.ball_mem_nhds _ zero_lt_one)
    (.of_forall fun r => (hi r).aestronglyMeasurable) (hi a) hj.aestronglyMeasurable
    ((data_ae h).mono fun x hx r hr => hB (r,position U V x)
      ⟨Metric.ball_subset_closedBall hr,hx⟩) (integrable_const B)
    (.of_forall fun x r _ => hd r (position U V x))).2

end Wits.Gaussian.V13.FixedPath
