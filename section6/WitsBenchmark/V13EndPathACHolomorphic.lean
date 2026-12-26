/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACDerivative_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

theorem phase_diff_integral (hab : a ≤ b) (hr : 0 < R)
    (hc : ContinuousOn (Function.uncurry f) (closedBall τ R ×ˢ Icc a b))
    (hd : ∀ z ∈ closedBall τ R, ∀ x ∈ Icc a b, DifferentiableAt ℂ (fun t => f t x) z) :
    DifferentiableAt ℂ (fun z => ∫ x in a..b, f z x) τ := by
  obtain ⟨B,hB⟩ := ((isCompact_closedBall τ R).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hR : 0 < R/2 := by positivity
  have hsub (z : ℂ) (hz : z ∈ ball τ (R/2)) : closedBall z (R/2) ⊆ closedBall τ R := by
    intro w hw
    rw [mem_closedBall] at hw ⊢
    rw [mem_ball] at hz
    linarith only [dist_triangle w z τ,hw,hz]
  have hsm (z : ℂ) (hz : z ∈ ball τ (R/2)) := hsub z hz (mem_closedBall_self hR.le)
  have hsec (z : ℂ) (hz : z ∈ closedBall τ R) : ContinuousOn (f z) (Icc a b) :=
    hc.comp (f:=fun x => (z,x)) (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => ⟨hz,hx⟩
  have hf := hsec τ (mem_closedBall_self hr.le)
  let D (z : ℂ) (x : ℝ) := deriv (fun t => f t x) z
  simp only [intervalIntegral.integral_of_le hab]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (Ioc a b)) (F:=f) (F':=D) (bound:=fun _ => B*(R/2)⁻¹) (Metric.ball_mem_nhds _ hR) ?_
    (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (phase_deriv_meas hr hsec (hd τ (mem_closedBall_self hr.le))) ?_
    (integrable_const _) ?_).2.differentiableAt
  · filter_upwards [ball_mem_nhds τ hR] with z hz
    exact ((hsec z (hsm z hz)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx z hz
    exact phase_deriv_estimate (g:=fun t => f t x) hR (fun w hw =>
      (hd w (hsub z hz hw) x (Ioc_subset_Icc_self hx)).differentiableWithinAt)
      fun w hw => hB (w,x) ⟨hsub z hz hw,Ioc_subset_Icc_self hx⟩
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx z hz
  exact (hd z (hsm z hz) x (Ioc_subset_Icc_self hx)).hasDerivAt

end Wits.Gaussian.V13.FixedPath
