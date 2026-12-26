/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseComplexRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {R y : ℝ} {u : ℂ} {h H : ℝ → ℝ}

theorem row_cap (q : Bool) (hu : ‖u‖ ≤ R) (hh : |h y| ≤ 45)
    (hH : |H y| ≤ columnMax y) :
    ‖rowValue q h H u y‖ ≤ responseCap R y ∧
    ‖rowDeriv q h H u y‖ ≤ responseCap R y := by
  have hh' : ‖(h y:ℂ)‖ ≤ 45 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have he := (norm_sub_le _ _).trans (add_le_add hu hh')
  have ht : ‖(y:ℂ)-u‖ ≤ |y|+R := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (le_refl _) hu
  obtain ⟨ha,hb⟩ := fac_prime_bounds q he ht
  have hw := row_weight_bound hu hH
  rw [rowValue,rowDeriv,norm_mul (testFactor _ _ _ _),norm_mul (testPrime _ _ _),
    responseCap,←mul_assoc (tail 0 y),mul_comm (tail 0 y*_)]
  exact ⟨mul_le_mul ha hw (norm_nonneg _) ((norm_nonneg _).trans ha),
    mul_le_mul hb hw (norm_nonneg _) ((norm_nonneg _).trans hb)⟩

theorem row_integrable (q : Bool) (hc : Continuous h) (hd : Continuous H)
    (hh : ∀ y, |h y| ≤ 45) (hH : ∀ y, |H y| ≤ columnMax y) (u : ℂ) :
    Integrable (rowValue q h H u) := by
  refine (response_integrable ‖u‖).mono' ?_
    (ae_of_all _ fun y => (row_cap q (le_refl _) (hh y) (hH y)).1)
  apply Continuous.aestronglyMeasurable
  unfold rowValue
  cases q <;> simp only [testFactor,complexPhi,Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem analytic_integral (q : Bool) (hc : Continuous h) (hd : Continuous H)
    (hh : ∀ y, |h y| ≤ 45) (hH : ∀ y, |H y| ≤ columnMax y) :
    Differentiable ℂ (fun u => ∫ y, rowValue q h H u y) := by
  intro z
  let R := ‖z‖+1
  have he (a : ℂ) (ha : a ∈ Metric.ball z 1) : ‖a‖ ≤ R := by
    rw [Metric.mem_ball,dist_eq_norm] at ha
    have hw := norm_add_le (a-z) z
    rw [sub_add_cancel] at hw
    unfold R
    linarith
  have hm : AEStronglyMeasurable (rowDeriv q h H z) volume := by
    apply Continuous.aestronglyMeasurable
    unfold rowDeriv
    cases q <;> simp only [testPrime,complexPhi,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hi := row_integrable q hc hd hh hH
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=rowValue q h H) (F':=rowDeriv q h H) (x₀:=z) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun a => (hi a).aestronglyMeasurable) (hi z) hm
    (ae_of_all _ fun y a ha => (row_cap q (he a ha) (hh y) (hH y)).2)
    (response_integrable R) (ae_of_all _ fun y a _ => row_prime q h H a y)).2.differentiableAt

end Ellipse

end Wits.Gaussian.V14.Phase
