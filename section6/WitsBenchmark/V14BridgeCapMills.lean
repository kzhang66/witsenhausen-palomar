/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterLimits
public import WitsBenchmark.PracRuleConstant

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Estimate
open Reference Outer Central
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
variable {r x : ℝ}
/-- At w = 5/x, the extra term pays for rounding in the exponential. -/
def m (w : ℝ) := w - w^3 + 3*w^5 - 15*w^7 + 105*w^9 - 800*w^11
def primitive (x : ℝ) := -(5*dens classical x*m (5/x))
def slope (x : ℝ) := dens classical x * (1+(5/x)^10*(145-8800*(5/x)^2))

theorem small (hx : 49.4 ≤ x) : 0 < 5/x ∧ 5/x ≤ 0.11 := by
  have h : 0 < x := by linarith
  exact ⟨by positivity, (div_le_iff₀ h).mpr (by linarith)⟩

theorem m_pos (hx : 49.4 ≤ x) : 0 < m (5/x) := by
  obtain ⟨h₁,h₂⟩ := small hx
  generalize 5/x = u at h₁ h₂ ⊢
  have h₃ : u^2 ≤ 0.11^2 := pow_le_pow_left₀ h₁.le h₂ _
  have hp : 0 < 1-u^2 := by linarith
  have hq : 0 < 3-15*u^2 := by linarith
  have ht : 0 < 105-800*u^2 := by linarith
  rw [show m u = u*(1-u^2)+u^5*(3-15*u^2)+u^9*(105-800*u^2) by unfold m; ring]
  positivity

theorem slope_ge (hx : 49.4 ≤ x) : dens classical x ≤ slope x := by
  obtain ⟨h₁,h₂⟩ := small hx
  have h₃ := pow_le_pow_left₀ h₁.le h₂ 2
  have h₄ : 0 ≤ 145 - 8800*(5/x)^2 := by linarith
  exact le_mul_of_one_le_right (gaussianPDFReal_nonneg ..) (le_add_of_nonneg_right (by positivity))

theorem dens_slope (x : ℝ) :
    HasDerivAt (dens classical) (-(x/25)*dens classical x) x := by
  have h : dens classical = fun t => (Real.sqrt (2*Real.pi))⁻¹/5 * Real.exp (-(t^2)/50) :=
    funext (Debit.dens_eq (p:=classical) rfl)
  rw [h]
  convert ((((hasDerivAt_id' x).pow 2).neg.div_const 50).exp.const_mul
    ((Real.sqrt (2*Real.pi))⁻¹/5)) using 1
  try any_goals (funext _; rfl)
  simp only [Pi.neg_apply,Pi.pow_apply,Pi.sub_apply,Pi.add_apply,Pi.div_apply,Pi.mul_apply]
  ring

theorem mills_slope (hx : 49.4 ≤ x) : HasDerivAt primitive (slope x) x := by
  have hp : 0 < x := by linarith
  have a := (hasDerivAt_const x (5:ℝ)).div (hasDerivAt_id' x) hp.ne'
  have b := (((((a.sub (a.pow 3)).add ((a.pow 5).const_mul 3)).sub
    ((a.pow 7).const_mul 15)).add ((a.pow 9).const_mul 105)).sub ((a.pow 11).const_mul 800))
  refine HasDerivAt.congr_deriv (f:=primitive) (((dens_slope x).const_mul 5).mul b).neg ?_
  simp only [Pi.neg_apply,Pi.pow_apply,Pi.sub_apply,Pi.add_apply,Pi.div_apply,Pi.mul_apply]
  unfold slope
  have h0 := hp.ne'
  norm_num
  simp only [div_pow]
  field_simp
  ring

theorem vanish : Tendsto primitive atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => x^2/50) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hd : Tendsto (dens classical) atTop (𝓝 0) := by
    have hs := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh).const_mul ((Real.sqrt (2*Real.pi))⁻¹/5)
    simpa only [show dens classical = fun x => (Real.sqrt (2*Real.pi))⁻¹/5 *
        Real.exp (-(x^2)/50) from funext (Debit.dens_eq (p:=classical) rfl),
      Function.comp_def,neg_div,mul_zero] using! hs
  have hm : Continuous m := by unfold m;fun_prop
  have hw : Tendsto (fun x : ℝ => 5/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hz := ((hd.const_mul 5).mul (hm.continuousAt.tendsto.comp hw)).neg
  change Tendsto (fun x => -(5*dens classical x*m (5/x))) atTop (𝓝 0)
  simpa only [zero_mul,mul_zero,neg_zero,Function.comp_def] using hz

theorem mass_bound (hr : 49.4 ≤ r) : Outer.Q classical r ≤ 5 * dens classical r * m (5/r) := by
  have hd : 0 < dens classical r := by
    rw [Debit.dens_eq (p:=classical) rfl]
    positivity
  have hp : ∀ x ∈ Ioi r, 0 ≤ slope x :=
    fun x hx => (gaussianPDFReal_nonneg ..).trans (slope_ge (hr.trans (le_of_lt hx)))
  have hq := integral_Ioi_of_hasDerivAt_of_nonneg (a:=r)
    (mills_slope hr).continuousAt.continuousWithinAt
    (fun x hx => mills_slope (hr.trans (le_of_lt hx))) hp vanish
  rw [zero_sub,primitive,neg_neg] at hq
  have hi : IntegrableOn slope (Ioi r) := by
    apply Classical.byContradiction
    intro hn
    rw [integral_undef hn] at hq
    exact (mul_pos (mul_pos (by norm_num : (0:ℝ) < 5) hd) (m_pos hr)).ne hq
  rw [Outer.Q_eq,← hq]
  exact setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn hi measurableSet_Ioi
    (fun x hx => slope_ge (hr.trans (le_of_lt hx)))
end Wits.Gaussian.V14.RayProof.Midpoint.Estimate
