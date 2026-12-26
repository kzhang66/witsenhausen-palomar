/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleDiag

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {F : ℂ → ℂ} {z : ℂ}

theorem cauchy_24 (hd : DifferentiableOn ℂ F (Metric.closedBall z 24))
    (hb : ∀ w ∈ Metric.closedBall z 24, ‖F w‖ ≤ B) (n : ℕ) :
    ‖iteratedDeriv n F z‖ ≤ (n.factorial:ℝ) * (B * (1/24)^n) := by
  let R : ℝ≥0 := ⟨24,by norm_num⟩
  have hs := hd.hasFPowerSeriesOnBall (R:=R)
    (show 0 < R by exact_mod_cast (show (0:ℝ)<(R:ℝ) by change (0:ℝ)<24;norm_num))
  have hr : 1 < (R:ENNReal) := by
    exact_mod_cast (show (1:ℝ)<(R:ℝ) by change (1:ℝ)<24;norm_num)
  rw [nth_identity hs hr,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hv := (cauchyPowerSeries F z 24 n).le_opNorm (fun _ => (1:ℂ))
  simp only [norm_one,Finset.prod_const_one,mul_one] at hv
  apply hv.trans
  apply (norm_cauchyPowerSeries_le _ _ _ _).trans
  rw [abs_of_pos (by norm_num : (0:ℝ)<24),one_div]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hc (θ : ℝ) (_ : θ ∈ uIoc 0 (2*Real.pi)) :
      ‖‖F (circleMap z 24 θ)‖‖ ≤ B := by
    rw [norm_norm]
    exact hb _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere z (by norm_num) θ))
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const hc
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)] at ht
  rw [inv_mul_le_iff₀ (by positivity : (0:ℝ)<2*Real.pi),mul_comm _ B]
  exact le_trans (le_abs_self _) ht

theorem analytic_nth (hd : AnalyticAt ℂ F z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n F) z := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hd
  | succ n ih => rw [iteratedDeriv_succ];exact ih.deriv

end Wits.Gaussian.Reference.Rule
