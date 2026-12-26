/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleWeights
public import Wits.Entire

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def coeff (F : ℂ → ℂ) (n : ℕ) := (cauchyPowerSeries F 0 3.5 n (fun _ => 1)).re

variable {F : ℂ → ℂ}

theorem cauchy_major (h : ∀ z : ℂ, ‖z‖ ≤ 3.5 → ‖F z‖ ≤ B) (n : ℕ) :
    |coeff F n| ≤ B * (2/7)^n := by
  have hp := Real.pi_pos
  have hc : (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, ‖F (circleMap 0 3.5 θ)‖) ≤ B := by
    have hb : ∀ θ ∈ uIoc 0 (2*Real.pi), ‖‖F (circleMap 0 3.5 θ)‖‖ ≤ B := by
      intro θ _
      rw [Real.norm_eq_abs,abs_norm]
      exact h _ (by norm_num [abs_div])
    have ht := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs,sub_zero,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)] at ht
    rw [inv_mul_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi),mul_comm _ B]
    exact le_trans (le_abs_self _) ht
  refine (Complex.abs_re_le_norm _).trans ?_
  have hv := (cauchyPowerSeries F 0 3.5 n).le_opNorm (fun _ => (1:ℂ))
  simp only [norm_one,Finset.prod_const_one,mul_one] at hv
  apply hv.trans
  apply (norm_cauchyPowerSeries_le _ _ _ _).trans
  rw [show |(3.5:ℝ)|⁻¹ = 2/7 by norm_num [abs_div]]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem power_to_re (F : ℂ → ℂ) (x : ℝ) (n : ℕ) :
    Complex.reCLM ((cauchyPowerSeries F 0 3.5 n) (fun _ => (x:ℂ))) = coeff F n * x^n := by
  let l := cauchyPowerSeries F 0 3.5 n
  have he := l.map_smul_univ (fun _ => (x:ℂ)) (fun _ => (1:ℂ))
  simp only [smul_eq_mul,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  change (l (fun _ => (x:ℂ))).re = (l (fun _ => (1:ℂ))).re * x^n
  rw [he,← Complex.ofReal_pow]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

theorem real_series (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hx : |x| ≤ 1) : HasSum (fun n => coeff F n * x^n) (F x).re := by
  let R : ℝ≥0 := ⟨3.5,by norm_num⟩
  have hg := hf.hasFPowerSeriesOnBall (R:=R) (show 0 < R by exact_mod_cast (show (0:ℝ) < (R:ℝ) by change (0:ℝ) < 3.5;norm_num))
  have hb : (x:ℂ) ∈ Metric.eball (0:ℂ) (R:ENNReal) := by
    rw [Metric.mem_eball,edist_dist]
    rw [← ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_lt_ofReal_iff (by change (0:ℝ)<3.5;norm_num),dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    change |x| < 3.5
    linarith
  have hh := Complex.reCLM.hasSum (hg.hasSum hb)
  rw [zero_add] at hh
  simp only [← power_to_re]
  exact hh

end Wits.Gaussian.Reference.Rule
