/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleRisk
public import WitsBenchmark.PracRuleAngle_M
public import WitsBenchmark.PracRuleGaussian

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem disk_difference {F : ℂ → ℂ} (hd : Differentiable ℂ F)
    (h : ∀ z : ℂ, ‖z‖ ≤ 3.5 → ‖F z‖ ≤ B) (hx : |x| ≤ 1) :
    |(F x).re-(F 0).re| ≤ B*(2/7)*|x| * (1-2/7)⁻¹ := by
  have h0 : coeff F 0 = (F 0).re := by
    have hs := real_series (x:=0) hd.differentiableOn (by norm_num)
    have he : (fun n => coeff F n * (0:ℝ)^n) = fun n => if n=0 then coeff F 0 else 0 := by
      funext n
      split
      next h => subst n;simp
      next h => rw [zero_pow h,mul_zero]
    rw [he,Complex.ofReal_zero] at hs
    exact (hasSum_ite_eq 0 (coeff F 0)).unique hs
  have ht := (hasSum_nat_add_iff' 1).mpr (real_series hd.differentiableOn hx)
  simp only [Finset.range_one,Finset.sum_singleton,pow_zero,mul_one,h0] at ht
  have hg := geometric_major (B*(2/7)*|x|)
  have hu : ∀ i : ℕ, |coeff F (i+1)*x^(i+1)| ≤ decay (B*(2/7)*|x|) i := by
    intro i
    rw [abs_mul,abs_pow,pow_succ]
    have hv := mul_le_of_le_one_left (abs_nonneg x) (pow_le_one₀ (abs_nonneg _) hx (n:=i))
    apply (mul_le_mul (cauchy_major h (i+1)) hv (by positivity)
      ((abs_nonneg _).trans (cauchy_major h _))).trans
    unfold decay
    rw [pow_succ]
    exact le_of_eq (by ring)
  rw [abs_le]
  exact ⟨hasSum_le (fun i => (abs_le.mp (hu i)).1) hg.neg ht,
    hasSum_le (fun i => (abs_le.mp (hu i)).2) ht hg⟩

theorem exp_7 : exp 7 ≤ 34000 := (Real.exp_le_exp.mpr (by norm_num : (7:ℝ) ≤ 10.4)).trans exp_est.2

theorem risk_move (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65)
    (hu : |u| ≤ 65) (hv : |v-u| ≤ unitErr) :
    |R f v-R f u| ≤ 10^9*unitErr := by
  let F := fun z : ℂ => riskC f ((u:ℂ)+z)
  have hd : Differentiable ℂ F := (risk_entire hm hf).comp (differentiable_const _ |>.add differentiable_id)
  have he (z : ℂ) (hz : ‖z‖ ≤ 3.5) : ‖F z‖ ≤ 10^9 := by
    have h1 := (norm_add_le (u:ℂ) z).trans (add_le_add (by
      rwa [Complex.norm_real,Real.norm_eq_abs] : ‖(u:ℂ)‖ ≤ 65) hz)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz) 2
    rw [sq_abs] at h2
    have hi : ((u:ℂ)+z).im^2/2 ≤ 7 := by
      rw [Complex.add_im,Complex.ofReal_im,zero_add];linarith
    apply (norm_risk hf _).trans
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add h1 (le_refl (65:ℝ))) 2)
      ((Real.exp_le_exp.mpr hi).trans exp_7) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have hh := disk_difference hd he (hv.trans (by linarith only [unit_small]))
  simp only [F,Complex.ofReal_sub,add_sub_cancel,add_zero,risk_on_real hm,Complex.ofReal_re] at hh
  exact hh.trans (by linarith only [hv,unit_positive])

end Wits.Gaussian.Reference.Rule
