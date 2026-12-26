/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndLevelContour

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {D c : ℝ}

theorem shift (ha : ∀ z : ℂ, z.im ∈ [[0,c]] → AnalyticAt ℂ F z)
    (hh : ∀ x : ℝ, ∀ y ∈ [[0,c]], ‖F (x+y*I)‖ ≤ D * Real.exp (-(x^2/4)))
    (hf : Integrable (fun x : ℝ => F x)) (hg : Integrable (fun x : ℝ => F (x+c*I))) :
    (∫ x : ℝ, F x) = ∫ x : ℝ, F (x+c*I) := by
  have h₁ := intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id
  have h₂ := intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id
  have h₃ := (side_limit hh id (fun _ => rfl)).const_mul I
  have h₄ := (side_limit hh (fun r => -r) (fun r => neg_sq r)).const_mul I
  have ht := ((h₁.sub h₂).add h₃).sub h₄
  rw [mul_zero,add_zero,sub_zero] at ht
  have he : Tendsto (fun _ : ℝ => (0:ℂ)) atTop
      (𝓝 ((∫ x : ℝ, F x) - ∫ x : ℝ, F (x+c*I))) :=
    ht.congr (fun r => rectangle ha r)
  exact sub_eq_zero.mp (tendsto_nhds_unique he tendsto_const_nhds)

def tilt (F : ℂ → ℂ) (w : ℝ) (z : ℂ) :=
  Complex.exp (-(w:ℂ) * I * z) * F z

theorem tilt_norm (F : ℂ → ℂ) (w x t : ℝ) :
    ‖tilt F w (x+t*I)‖ = Real.exp (w*t) * ‖F (x+t*I)‖ := by
  rw [tilt,norm_mul,Complex.norm_exp]
  simp

theorem tilt_analytic {z : ℂ} (ha : AnalyticAt ℂ F z) (w : ℝ) :
    AnalyticAt ℂ (tilt F w) z := by
  have hd : Differentiable ℂ (fun u : ℂ => Complex.exp (-(w:ℂ) * I * u)) := by fun_prop
  exact (hd.analyticAt z).mul ha

end Wits.Gaussian.V13.Discrete
