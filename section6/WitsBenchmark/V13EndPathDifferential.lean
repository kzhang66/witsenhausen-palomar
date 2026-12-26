/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathSquare_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem parameter_cont (h : Data μ U V M) {F : ℝ → ℝ × ℝ → ℝ}
    (hf : Continuous (Function.uncurry F)) :
    Continuous (fun a => avg μ U V (F a)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hc : IsCompact (Metric.closedBall a 1 ×ˢ squareBox M) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hi (r : ℝ) := average_integrable h (F:=F r)
    (hf.comp (continuous_const.prodMk continuous_id))
  refine continuousAt_of_dominated (F:=fun r x => F r (position U V x))
    (.of_forall fun r => (hi r).aestronglyMeasurable) ?_ (integrable_const B) ?_
  · filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with r hr
    filter_upwards [data_ae h] with x hx
    exact hB (r,position U V x) ⟨Metric.ball_subset_closedBall hr,hx⟩
  · exact .of_forall fun x =>
      (hf.comp (continuous_id.prodMk (continuous_const (y:=position U V x)))).continuousAt

theorem zero_factor {u v : ℝ → ℝ} {d a : ℝ} (hu : HasDerivAt u d a)
    (hz : u a = 0) (hv : ContinuousAt v a) :
    HasDerivAt (fun t => u t*v t) (d*v a) a := by
  rw [hasDerivAt_iff_tendsto_slope] at hu ⊢
  refine (hu.mul (hv.tendsto.mono_left nhdsWithin_le_nhds)).congr' (.of_forall ?_)
  intro x
  simp only [slope_def_field,hz,zero_mul,sub_zero]
  ring

def fit (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) :=
  avg μ U V (cost y (post μ U V t y) t)
def firstVar (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) :=
  avg μ U V (change y (post μ U V t y) t)
def secondVar (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) :=
  avg μ U V (diag y (post μ U V t y) t) -
    2*postD μ U V t y*avg μ U V (l1 y (post μ U V t y) t)

theorem point_variations (h : Data μ U V M) (a y : ℝ) :
    HasDerivAt (fun r => fit μ U V r y) (firstVar μ U V a y) a ∧
    HasDerivAt (fun r => firstVar μ U V r y) (secondVar μ U V a y) a := by
  let b := post μ U V a y
  have hm := moment_diff h a b y
  have hu := (derivative_mean h a y).sub_const b
  have he : post μ U V a y-b = 0 := sub_self _
  have hx := (hu.const_mul 2)
  have h₁ : 2*(post μ U V a y-b) = 0 := by rw [he,mul_zero]
  have h₂ : (post μ U V a y-b)^2 = 0 := by rw [he];norm_num
  have hy : avg μ U V (factor y b a) = 0 := by
    rw [shift_first h]
    unfold b post
    rw [div_mul_cancel₀ _ (mass_pos h a y).ne',sub_self]
  constructor
  · have hd := (hm.2.2.1.sub (zero_factor hx h₁ hm.2.1.continuousAt)).add
      (zero_factor (hu.pow 2) h₂ hm.1.continuousAt)
    simp only [hy,he,pow_one,mul_zero,zero_mul,sub_zero,add_zero,
      Nat.reduceSub] at hd
    exact hd.congr_of_eventuallyEq (.of_forall fun r => shift_cost h y r b (post μ U V r y))
  · have hc := parameter_cont h (F:=l1 y b)
      (by unfold Function.uncurry l1 Flow.D gauss atTime;fun_prop)
    have hj := parameter_cont h (F:=l0 y)
      (by unfold Function.uncurry l0 bell gauss atTime;fun_prop)
    have hd := (hm.2.2.2.sub (zero_factor hx h₁ hc.continuousAt)).add
      (zero_factor (hu.pow 2) h₂ hj.continuousAt)
    simp only [he,pow_one,mul_zero,zero_mul,add_zero,Nat.reduceSub] at hd
    exact hd.congr_of_eventuallyEq (.of_forall fun r => shift_change h y r b (post μ U V r y))

end Wits.Gaussian.V13.FixedPath
