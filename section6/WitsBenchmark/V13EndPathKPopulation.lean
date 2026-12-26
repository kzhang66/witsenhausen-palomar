/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKFrozen

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def atSource (μ : Measure Ω) (U V : Ω → ℝ) (a : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ) (y : ℝ) (x : Ω) :=
  f y (post μ U V a y) a (position U V x)

theorem source_integrability (h : Data μ U V M) (a : ℝ) :
    Integrable (Function.uncurry (atSource μ U V a change)) (volume.prod μ) ∧
    Integrable (Function.uncurry (atSource μ U V a diag)) (volume.prod μ) := by
  obtain ⟨R,hr,hm,hu⟩ := radius h a
  obtain ⟨B,hb,hw⟩ := uniform_estimates h hr hm
  have hh := hu a (Metric.mem_ball_self zero_lt_one)
  have he := hw a hh
  have hk := ((weighted_int R).const_mul B).mul_prod (integrable_const (μ:=μ) (1:ℝ))
  have hf := h.first
  have hg := h.second
  have hc := (post_growth h a).1.measurable
  have hi := (Measure.quasiMeasurePreserving_snd (μ:=(volume:Measure ℝ))).ae (data_ae h)
  have bound (y : ℝ) (x : Ω) (hx : position U V x ∈ squareBox M) :
      B*(1+|y|)^2*bell y a (position U V x) ≤ B*weighted R y*1 := by
    rw [mul_one,weighted,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (tail_le (hh _ hx) _) (by positivity)
  constructor
  · refine hk.mono' (Measurable.aestronglyMeasurable ?_) ?_
    · unfold Function.uncurry atSource change position bell gauss atTime;fun_prop
    · filter_upwards [hi] with p hp
      rw [Real.norm_eq_abs]
      exact (he p.1 _ hp).2.1.trans (bound _ _ hp)
  · refine hk.mono' (Measurable.aestronglyMeasurable ?_) ?_
    · unfold Function.uncurry atSource diag position bell gauss atTime;fun_prop
    · filter_upwards [hi] with p hp
      rw [Real.norm_eq_abs]
      exact (he p.1 _ hp).2.2.2.trans (bound _ _ hp)

theorem frozen_average (h : Data μ U V M) (a : ℝ) :
    (∫ y, avg μ U V (diag y (post μ U V a y) a)) =
      ∫ x, V x^2*deriv (deriv (fixedRisk (post μ U V a))) (current U V a x) ∂μ := by
  change (∫ y, ∫ x, atSource μ U V a diag y x ∂μ) = _
  rw [integral_integral_swap (source_integrability h a).2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [(frozen_second h _ _).2,←integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by
    simp only [atSource,diag,position,current,fixedSecond,bell];ring)

theorem first_average (h : Data μ U V M) (a : ℝ) :
    mmseD μ U V a =
      ∫ x, V x*deriv (fixedRisk (post μ U V a)) (current U V a x) ∂μ := by
  change (∫ y, ∫ x, atSource μ U V a change y x ∂μ) = _
  rw [integral_integral_swap (source_integrability h a).1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [(frozen_first h _ _).2,←integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by
    simp only [atSource,change,position,current,fixedFirst,bell];ring)

end Wits.Gaussian.V13.FixedPath
