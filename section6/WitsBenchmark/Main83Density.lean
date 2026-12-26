/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main82Final

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77.Width
open Parameters Reference
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option Elab.async false
variable {a b : ℝ} {f g : ℝ → ℝ}

def ρ (t : ℝ) : ℝ := Central.dens classical t

theorem rho_eq (t : ℝ) :
    ρ t = (Real.sqrt (2*Real.pi*25))⁻¹ * Real.exp (-t^2/50) := by
  have hc_ : ∀ (m v x : ℝ) (h : 0 ≤ v), ProbabilityTheory.gaussianPDFReal m (⟨v,h⟩ : NNReal) x = (Real.sqrt (2*Real.pi*v))⁻¹*Real.exp (-(x-m)^2/(2*v)) := fun _ _ _ _ => rfl
  norm_num [ρ,Central.dens,hc_,classical]

theorem rho_cont : Continuous ρ := by
  simp_rw [show ρ = fun t => (Real.sqrt (2*Real.pi*25))⁻¹ * Real.exp (-t^2/50) from funext rho_eq]
  fun_prop

theorem rho_pos (t : ℝ) : 0 < ρ t := by rw [rho_eq]; positivity

theorem rho_deriv (t : ℝ) : HasDerivAt ρ (-(t/25)*ρ t) t := by
  rw [show ρ = fun t => (Real.sqrt (2*Real.pi*25))⁻¹ * Real.exp (-t^2/50) from funext rho_eq]
  refine HasDerivAt.congr_deriv (((((hasDerivAt_id' t).fun_pow 2).fun_neg.div_const 50).exp.const_mul
    ((Real.sqrt (2*Real.pi*25))⁻¹))) (Eq.symm ?_)
  ring

def Q (a b : ℝ) (f : ℝ → ℝ) : ℝ := ∫ t in a..b, ρ t * f t

theorem qsub (a b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Q a b (fun t => f t - g t) = Q a b f - Q a b g := by
  unfold Q
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub ((rho_cont.mul hf).intervalIntegrable _ _)
    ((rho_cont.mul hg).intervalIntegrable _ _)

theorem qadd (a b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Q a b (fun t => f t + g t) = Q a b f + Q a b g := by
  unfold Q
  simp_rw [mul_add]
  exact intervalIntegral.integral_add ((rho_cont.mul hf).intervalIntegrable _ _)
    ((rho_cont.mul hg).intervalIntegrable _ _)

theorem qmul (a b k : ℝ) (f : ℝ → ℝ) :
    Q a b (fun t => k * f t) = k * Q a b f := by
  unfold Q
  simp_rw [mul_left_comm (ρ _) k]
  rw [intervalIntegral.integral_const_mul]

theorem qconst (a b k : ℝ) : Q a b (fun _ => k) = k * Q a b (fun _ => 1) := by
  simpa only [mul_one] using qmul a b k (fun _ => 1)

theorem qnonneg (hab : a ≤ b) (hf : ∀ z ∈ Icc a b, 0 ≤ f z) : 0 ≤ Q a b f :=
  intervalIntegral.integral_nonneg hab (fun z hz => mul_nonneg (rho_pos z).le (hf z hz))

set_option backward.isDefEq.respectTransparency false in
theorem q_raw (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ z in Ioo a b, f z ∂classical.source) = Q a b f := by
  rw [source,gaussianReal_of_var_ne_zero _ classical.Vpos,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioo,
    Q,intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
  simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul]
  rfl

theorem q_mass (hab : a < b) :
    Q a b (fun _ => 1) = classical.source.real (Ioo a b) ∧
    0 < Q a b (fun _ => 1) := by
  have hp : classical.source (Ioo a b) ≠ 0 := by
    intro h
    have h' := gaussianReal_absolutelyContinuous' 0 classical.Vpos h
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h'
    exact (not_le.mpr (sub_pos.mpr hab)) h'
  rw [← q_raw hab.le,setIntegral_const,smul_eq_mul,mul_one]
  exact ⟨rfl,ENNReal.toReal_pos hp (measure_ne_top _ _)⟩

theorem normalized (hab : a < b) (f : ℝ → ℝ) :
    (∫ z, f z ∂ProbabilityTheory.cond classical.source (Ioo a b)) =
    Q a b f / Q a b (fun _ => 1) := by
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
      q_raw hab.le,(q_mass hab).1,measureReal_def,div_eq_inv_mul]

theorem first_sign (hab : a < b) (m : ℝ) (hm : Q a b id = m * Q a b (fun _ => 1)) :
    0 ≤ m * (a+b) := by
  have h : Q a b id = 25 * (ρ a - ρ b) := by
    have he : ∀ t : ℝ, HasDerivAt (fun z => -25 * ρ z) (ρ t * id t) t := by
      intro t
      convert (rho_deriv t).const_mul (-25) using 1
      simp only [id_eq];ring
    unfold Q
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
      ((rho_cont.mul continuous_id).intervalIntegrable _ _)]
    ring
  rw [h] at hm
  have hd := (q_mass hab).2
  rcases le_total 0 (a+b) with h₁|h₁
  · have hr : ρ b ≤ ρ a := by
      rw [rho_eq,rho_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) h₁])) (by positivity)
    exact mul_nonneg (nonneg_of_mul_nonneg_left (by rw [← hm]; linarith) hd) h₁
  have hr : ρ a ≤ ρ b := by
    rw [rho_eq,rho_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) h₁])) (by positivity)
  exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonpos_left (by rw [← hm];linarith) hd) h₁

end Wits.Gaussian.V14.Staircase.Central77.Width
