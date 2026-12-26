/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathACRatio

@[expose] public section

/-! ### V13EndPathACDerivative -/
section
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

theorem phase_deriv_estimate {g : ℂ → ℂ} (hr : 0 < R)
    (hd : DifferentiableOn ℂ g (closedBall c R)) (hb : ∀ z ∈ closedBall c R, ‖g z‖ ≤ M) :
    ‖deriv g c‖ ≤ M*R⁻¹ := by
  let p := cauchyPowerSeries g c R
  have hh : ‖deriv g c‖ ≤ ‖p 1‖ := by
    have hp := DifferentiableOn.hasFPowerSeriesOnBall (R:=⟨R,hr.le⟩) hd hr
    rw [hp.hasFPowerSeriesAt.deriv]
    have h₀ := (p 1).le_opNorm (fun _ => (1:ℂ))
    simp only [norm_one,Finset.prod_const_one,mul_one] at h₀
    exact h₀
  have hI : (∫ θ : ℝ in (0)..2*Real.pi, ‖g (circleMap c R θ)‖) ≤ M*(2*Real.pi) := by
    have ha := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*Real.pi)
      (C:=M) (f:=fun θ => ‖g (circleMap c R θ)‖) (by
        intro θ _
        rw [norm_norm]
        apply hb
        rw [mem_closedBall,dist_eq_norm,circleMap,add_sub_cancel_left,norm_mul]
        simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr])
    rw [sub_zero,abs_of_pos Real.two_pi_pos,Real.norm_eq_abs] at ha
    exact (le_abs_self _).trans ha
  have hm := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [mul_left_comm,inv_mul_cancel₀ Real.two_pi_pos.ne',mul_one] at hm
  refine hh.trans ((norm_cauchyPowerSeries_le g c R 1).trans ?_)
  rw [abs_of_pos hr,pow_one]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathACLimits -/
section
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

theorem phase_deriv_meas (hR : 0 < R)
    (hc : ∀ z ∈ closedBall τ R, ContinuousOn (f z) (Icc a b))
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℂ (fun z => f z x) τ) :
    AEStronglyMeasurable (fun x => deriv (fun z => f z x) τ) (volume.restrict (Ioc a b)) := by
  let g (w : ℂ) (x : ℝ) := if ‖w‖ < R then w⁻¹ • (f (τ+w) x-f τ x) else (0:ℂ)
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ)) (f:=g)
  · intro w
    by_cases hw : ‖w‖ < R
    · simp only [g,if_pos hw]
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
      have h₁ := hc (τ+w) (by simpa [mem_closedBall,dist_eq_norm] using hw.le)
      exact (((h₁.sub (hc τ (mem_closedBall_self hR.le))).fun_const_smul _).mono Ioc_subset_Icc_self)
    simp only [g,if_neg hw]
    exact aestronglyMeasurable_const
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
  apply ((hd _ (Ioc_subset_Icc_self hx)).hasDerivAt.tendsto_slope_zero).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hR)] with w hw
  simp only [mem_ball,dist_zero_right] at hw
  simp only [g,if_pos hw]

end Wits.Gaussian.V13.FixedPath
end
end
