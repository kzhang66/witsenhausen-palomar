/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseRowsSize
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion
set_option maxRecDepth 24000
set_option maxHeartbeats 13500000
set_option Elab.async false
open V13.FixedPath V11 V13.Flow
variable {R y : ℝ} {u : ℂ} {h H : ℝ → ℝ}

/- Use the same dominated-differentiation calculation as
   V14PhaseEllipseComplexRows and V14PhaseEllipseRowsAnalytic with
   the wider column majorant in the moving comparison. -/
def columnMax (y : ℝ) := 2e14*Real.exp (0.004*(|y|+50))
def rowWeight (R : ℝ) := Real.exp (2*R^2+1) * 2e14
def responseCap (R y : ℝ) := tail 0 y * (rowWeight R * rowAlgebra (R+210) (|y|+R))

theorem response_integrable (R : ℝ) : Integrable (responseCap R) := by
  let r := Growth.con (R+210)
  let t := Growth.id.abs.add (Growth.con R)
  have h := ((r.add (Growth.con 1)).add (r.mul t)).add
    ((t.add r).add (((Growth.con 1).add (r.mul t)).mul t))
  exact tail_times_growth 0 ((Growth.con (rowWeight R)).mul h)

theorem row_weight_bound (hu : ‖u‖ ≤ R) (hH : |H y| ≤ columnMax y) :
    ‖complexPhi (y-u)*(H y:ℂ)‖ ≤ tail 0 y*rowWeight R := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm u).trans hu) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm u).trans hu) 2
  rw [sq_abs] at h₁ h₂
  have he : -((y-u.re)^2/2)+u.im^2/2+0.004*(|y|+50) ≤ -(y^2)/4+(2*R^2+1) := by
    nlinarith only [h₁,h₂,sq_nonneg (y-4*u.re),sq_nonneg (|y|-0.016),sq_abs y]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hH (norm_nonneg _)).trans ?_
  rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
    zero_sub,neg_sq,columnMax,gauss,tail,rowWeight,zero_pow (by decide : 2 ≠ 0),
    zero_div,Real.exp_zero,mul_one]
  have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (show 0 ≤ unitFactor*2e14 by
      exact mul_nonneg norm_pos.le (by positivity))
  rw [Real.exp_add,Real.exp_add,Real.exp_add] at hh
  linarith only [hh]

theorem row_cap (q : Bool) (hu : ‖u‖ ≤ R) (hh : |h y| ≤ 210)
    (hH : |H y| ≤ columnMax y) :
    ‖rowValue q h H u y‖ ≤ responseCap R y ∧
    ‖rowDeriv q h H u y‖ ≤ responseCap R y := by
  have hh' : ‖(h y:ℂ)‖ ≤ 210 := by rwa [Complex.norm_real,Real.norm_eq_abs]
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
    (hh : ∀ y, |h y| ≤ 210) (hH : ∀ y, |H y| ≤ columnMax y) (u : ℂ) :
    Integrable (rowValue q h H u) := by
  refine (response_integrable ‖u‖).mono' ?_
    (ae_of_all _ fun y => (row_cap q (le_refl _) (hh y) (hH y)).1)
  apply Continuous.aestronglyMeasurable
  unfold rowValue
  cases q <;> simp only [testFactor,complexPhi,Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem analytic_integral (q : Bool) (hc : Continuous h) (hd : Continuous H)
    (hh : ∀ y, |h y| ≤ 210) (hH : ∀ y, |H y| ≤ columnMax y) :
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


end Wits.Gaussian.V14.Phase.Ellipse.Motion
