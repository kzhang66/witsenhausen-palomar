/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterChannel
public import WitsBenchmark.V13EndPathPairBound
public import WitsBenchmark.V13EndPathEffort

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.FixedPath V13.Flow
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {U V : ℝ → ℝ} {a M : ℝ}

def fittedJ (μ : Measure ℝ) (K : ℝ) (S : ℝ → ℝ) :=
  J μ K S (Gaussian.post (μ.map S))

def along (U T : ℝ → ℝ) (a x : ℝ) := (1-a)*U x + a*T x

theorem along_eq (U T : ℝ → ℝ) (a : ℝ) : along U T a = current U (T-U) a := by
  funext x
  simp only [along,current,atTime,position,Pi.sub_apply]
  ring

theorem fittedJ_eq (h : Data μ U V M) (K : ℝ) :
    (fun t => fittedJ μ K (current U V t)) = paymentCost μ id U V K := by
  funext t
  have hs : Measurable (current U V t) := h.first.add (measurable_const.mul h.second)
  have hp : Gaussian.post (μ.map (current U V t)) = V13.FixedPath.post μ U V t := by
    funext y
    rw [conditional_expectation hs]
    simp only [V13.FixedPath.post,mass,avg,factor,bell,sub_zero,current]
  have hr := (observation_cont h t).2.1.measurable
  obtain ⟨R,_,_,hu⟩ := radius h t
  specialize hu t (Metric.mem_ball_self zero_lt_one)
  have hb : ∀ᵐ x ∂μ, |current U V t x| ≤ R := (data_ae h).mono (fun x hx => hu _ hx)
  have hf := finite_estimation hs hr hb (mean_bound h hu)
  unfold fittedJ J paymentCost
  rw [hp,(finite_law_risk hs hr hf).2]
  congr 1
  · rw [← integral_const_mul,penalty,avg]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    simp only [current,atTime,position,id_eq]
    ring
  · unfold risk mmse
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    rw [law_density hs,fit,avg]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    simp only [Gaussian.weighted,cost,bell,current,gauss_eq]

theorem along_cost {T : ℝ → ℝ} (h : Data μ U (T-U) M) (K : ℝ) :
    (fun t => fittedJ μ K (along U T t)) = paymentCost μ id U (T-U) K := by
  simp only [along_eq,fittedJ_eq h K]

omit [IsFiniteMeasure μ] in
theorem effort_data (h : Data μ U V M) {L : ℝ} (hl : 0 ≤ L) (hx : ∀ᵐ x ∂μ, |x| ≤ L) :
    Data μ (fun x => U x - id x) V (M+L) := by
  refine ⟨h.nonzero,h.size.trans (le_add_of_nonneg_right hl),h.first.sub measurable_id,h.second,?_⟩
  filter_upwards [h.bounds,hx] with x hi hj
  exact ⟨(abs_sub _ _).trans (add_le_add hi.1 hj),hi.2.trans (le_add_of_nonneg_right hl)⟩

theorem differentiated {T : ℝ → ℝ} (h : Data μ U (T-U) M) {L : ℝ}
    (hl : 0 ≤ L) (hx : ∀ᵐ x ∂μ, |x| ≤ L) (K a : ℝ) :
    HasDerivAt (fun t => fittedJ μ K (along U T t))
      (marginal μ (fun x => U x - id x) (T-U) K a + mmseD μ U (T-U) a) a ∧
    HasDerivAt (deriv (fun t => fittedJ μ K (along U T t)))
      (2*K*(∫ x, (T x-U x)^2 ∂μ) + deriv (deriv (mmse μ U (T-U))) a) a := by
  rw [along_cost h]
  exact segment_cost h (effort_data h hl hx) K a

end Wits.Gaussian.V14.Outer
