/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleCloudPrice_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}

theorem kernel_real (m u y : ℝ) :
    (1040:ℂ)*common y*wave m u y = ((m * gaussianPDFReal u 1 (y/1040):ℝ):ℂ) := by
  rw [mul_assoc,product_wave]
  have he : -((y:ℂ)/1040)^2/2 + phasor u y = -((y:ℂ)/1040-u)^2/2 := by
    unfold phasor;ring
  rw [he]
  have hd : gaussianPDFReal u 1 (y/1040) = unitFactor*exp (-(y/1040-u)^2/2) := by
    simp [gaussianPDFReal,unitFactor]
  rw [hd]
  push_cast
  ring

theorem physical_mode (m u : ι → ℝ) (k : ℕ) (y : ℝ) :
    (1040:ℂ)*common y*mode m u k y = (mom (vector m u (y/1040)) u k:ℂ) := by
  rw [mode,mom,Finset.mul_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,kernel_real,vector]
  push_cast
  rfl

theorem scale_projection (a b c : ℂ) : (a*b)^2/(a*c) = a*(b^2/c) := by
  by_cases ha : a=0
  · rw [ha];simp
  rw [mul_pow,pow_two a,mul_assoc,mul_div_mul_left _ _ ha,mul_div_assoc]

theorem real_mass (m u : ι → ℝ) (y : ℝ) :
    realAxis (analyticMass m u) y = pointDensity m u (y/1040)/1040 := by
  have he := physical_mode m u 0 y
  rw [mul_assoc] at he
  have hh := congrArg Complex.re he
  change (common y*mode m u 0 y).re = mom (vector m u (y/1040)) u 0/1040
  norm_num [Complex.mul_re] at hh
  rw [Complex.mul_re]
  linarith only [hh]

theorem real_price (m u : ι → ℝ) (y : ℝ) :
    realAxis (analyticCost m u) y = pointPrice m u (y/1040)/1040 := by
  have he : (1040:ℂ)*analyticCost m u y = (pointPrice m u (y/1040):ℂ) := by
    rw [analyticCost,← mul_assoc,pointPrice,fitCost,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_pow,← physical_mode,← physical_mode,← physical_mode,scale_projection,mul_sub]
  have hh := congrArg Complex.re he
  norm_num [Complex.mul_re] at hh
  unfold realAxis
  linarith only [hh]

end Wits.Gaussian.Reference.Rule
