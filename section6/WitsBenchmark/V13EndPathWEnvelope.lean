/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWResponse

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}


def polyMajor (u y : ℝ) :=
  gauss (y-u)*60000+gauss (y-u)*(y-u)^2*20000

theorem major_integral (u : ℝ) :
    Integrable (polyMajor u) ∧ (∫ y, polyMajor u y) = 80000 := by
  have hp : Integrable (fun y => gauss (y-u)) := by
    simp_rw [gauss_eq]
    exact integrable_gaussianPDFReal _ _
  have hm : Integrable (fun y => gauss (y-u)*(y-u)^2) :=
    shift_integrable u (Growth.id.sub (Growth.con u)).sq
  have h₁ : (∫ y, gauss (y-u)) = 1 := by
    simp_rw [gauss_eq]
    exact integral_gaussianPDFReal_eq_one _ one_ne_zero
  have h₂ : (∫ y, gauss (y-u)*(y-u)^2) = 1 := by
    rw [integral_sub_right_eq_self (fun y => gauss y*y^2) u]
    have he := unit_second.2
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at he
    simp only [smul_eq_mul,←gauss_eq,sub_zero] at he
    exact he
  refine ⟨(hp.mul_const _).add (hm.mul_const _),?_⟩
  unfold polyMajor
  rw [integral_add (hp.mul_const _) (hm.mul_const _),integral_mul_const,
    integral_mul_const,h₁,h₂]
  norm_num

def integrandFactor (force : Bool) (e t : ℂ) :=
  if force then e*(1+e*t/2) else e^2
def integrandC (force : Bool) (h : ℝ → ℝ) (z : ℂ) (y : ℝ) :=
  integrandFactor force (z-h y) (y-z)*complexPhi (y-z)
def responseC (force : Bool) (h : ℝ → ℝ) (x u : ℂ) :=
  0.04*(if force then u-x else (u-x)^2) + ∫ y, integrandC force h u y

theorem displacement_complex {z : ℂ} (y : ℝ) :
    ‖(y:ℂ)-z‖ ≤ |y-z.re|+|z.im| := by
  have he := Complex.norm_le_abs_re_add_abs_im ((y:ℂ)-z)
  simpa only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,
    abs_neg] using he

theorem factor_estimate {e t : ℂ} {r s : ℝ} (force : Bool)
    (he : ‖e‖ ≤ r) (ht : ‖t‖ ≤ s) :
    ‖integrandFactor force e t‖ ≤ r*(1+r*s/2)+r^2 := by
  have hr := (norm_nonneg e).trans he
  have hs := (norm_nonneg t).trans ht
  cases force
  · rw [integrandFactor,if_neg (by decide),norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) he _).trans (le_add_of_nonneg_left (by positivity))
  · rw [integrandFactor,if_pos rfl,norm_mul]
    refine le_trans (mul_le_mul he (norm_add_le _ _) (norm_nonneg _) hr) ?_
    rw [norm_one,norm_div,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
      (div_le_div_of_nonneg_right (mul_le_mul he ht (norm_nonneg _) hr)
        (by norm_num))) hr).trans (le_add_of_nonneg_right (sq_nonneg _))

end Wits.Gaussian.V13.FixedPath
