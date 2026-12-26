/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Rows
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-! Claim E.18. Gradient and cost rows at one policy value: Gaussian bound, tail of
the observations, and holomorphic dependence. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Shape

theorem quarter (c : ℝ) : Integrable (fun y : ℝ => Real.exp (-((y-c)^2/4))) ∧
    ∫ y : ℝ, Real.exp (-((y-c)^2/4)) ≤ 3.55 := by
  have he : (fun y : ℝ => Real.exp (-((y-c)^2/4))) =
      fun y => (fun u : ℝ => Real.exp (-(1/4)*u^2)) (y-c) := by
    funext y; simp only; congr 1; ring
  rw [he]
  refine ⟨(integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).comp_sub_right c,?_⟩
  rw [integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(1/4)*u^2)) c,integral_gaussian]
  rw [Real.sqrt_le_left (by norm_num)]
  have := Real.pi_lt_d2
  norm_num
  linarith only [this]

theorem linear_exp (a : ℝ) : 1 ≤ Real.exp (a^2/4) ∧ |a| ≤ Real.exp (a^2/4) := by
  have h := Real.add_one_le_exp (a^2/4)
  have h₁ : 0 ≤ (|a|/2-1)^2 := sq_nonneg _
  have h₂ := sq_abs a
  constructor <;> nlinarith only [h,h₁,h₂,sq_nonneg a]

theorem bell_wide {t : ℂ} (hi : |t.im| ≤ 0.8) :
    ‖bell t‖*Real.exp (t.re^2/4) ≤ 0.5512*Real.exp (-(t.re^2/4)) := by
  have h₀ : Real.exp 0.32 ≤ 1.378 := by
    have h := Real.exp_bound' (x := 0.32) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    refine h.trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h₁ : t.im^2/2 ≤ 0.32 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at this
    linarith only [this]
  have h₂ : -(t.re^2/2)+t.im^2/2+t.re^2/4 ≤ 0.32+-(t.re^2/4) := by linarith only [h₁]
  rw [bell_norm,mul_assoc,←Real.exp_add]
  have h₃ := Real.exp_le_exp.mpr h₂
  rw [Real.exp_add 0.32] at h₃
  have h₄ := Real.exp_pos (-(t.re^2/4))
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_right h₀ h₄.le)
  refine (mul_le_mul root_upper h₅ (Real.exp_pos _).le (by norm_num)).trans ?_
  linarith only [h₄]

theorem slopeK_quarter {e t : ℂ} (he : ‖e‖ ≤ 202) (hi : |t.im| ≤ 0.8) :
    ‖slopeK e t‖ ≤ 20400*Real.exp (-(t.re^2/4)) := by
  obtain ⟨h₁,h₂⟩ := linear_exp t.re
  have h₃ := bell_wide hi
  have h₄ : ‖(1:ℂ)+e*t/2‖ ≤ 182.8*Real.exp (t.re^2/4) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat]
    have h₅ := Complex.norm_le_abs_re_add_abs_im t
    have h₆ := mul_le_mul he (h₅.trans (add_le_add h₂ hi)) (norm_nonneg _) (by norm_num)
    linarith only [h₁,h₆]
  rw [slopeK,norm_mul,norm_mul]
  have h₅ := mul_le_mul he h₄ (norm_nonneg _) (by norm_num)
  refine (mul_le_mul_of_nonneg_right h₅ (norm_nonneg _)).trans ?_
  have h₆ := Real.exp_pos (-(t.re^2/4))
  linarith only [h₃,h₆]

theorem costK_quarter {e t : ℂ} (he : ‖e‖ ≤ 202) (hi : |t.im| ≤ 0.8) :
    ‖costK e t‖ ≤ 22500*Real.exp (-(t.re^2/4)) := by
  obtain ⟨h₁,-⟩ := linear_exp t.re
  have h₃ := bell_wide hi
  have h₄ : ‖bell t‖ ≤ ‖bell t‖*Real.exp (t.re^2/4) := le_mul_of_one_le_right (norm_nonneg _) h₁
  rw [costK,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he 2)
    (norm_nonneg _)).trans ?_
  have h₆ := Real.exp_pos (-(t.re^2/4))
  linarith only [h₃,h₄,h₆]

/-- A truncated gradient or cost row at the policy value `s` and the input `X`. -/
def rowP (φ : ℝ → ℂ) (B : ℝ) (X s : ℂ) : ℂ :=
  0.04*(s-X)+∫ y in (-B)..B, slopeK (s-φ y) (y-s)
def costP (φ : ℝ → ℂ) (B : ℝ) (X s : ℂ) : ℂ :=
  0.04*(s-X)^2+∫ y in (-B)..B, costK (s-φ y) (y-s)

theorem window_bound {f : ℝ → ℂ} {B c C : ℝ} (h0 : 0 ≤ B) (hC : 0 ≤ C)
    (hf : ∀ y ∈ Icc (-B) B, ‖f y‖ ≤ C*Real.exp (-((y-c)^2/4))) :
    ‖∫ y in (-B)..B, f y‖ ≤ C*3.55 := by
  obtain ⟨h₁,h₂⟩ := quarter c
  rw [intervalIntegral.integral_of_le (by linarith only [h0])]
  refine (norm_integral_le_of_norm_le (h₁.const_mul C).integrableOn
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun y hy =>
      hf y (Ioc_subset_Icc_self hy)))).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h₂) hC
  exact setIntegral_le_integral h₁ (ae_of_all _ fun y => (Real.exp_pos _).le)

section size
variable {φ : ℝ → ℂ} {B : ℝ} {X s : ℂ}

theorem policy_size (hφ : ∀ y ∈ Icc (-B) B, ‖φ y‖ ≤ 154) (hr : |s.re| ≤ 47) (hi : |s.im| ≤ 0.8)
    {y : ℝ} (hy : y ∈ Icc (-B) B) : ‖s-φ y‖ ≤ 202 ∧ |((y:ℂ)-s).im| ≤ 0.8 ∧
      ((y:ℂ)-s).re = y-s.re := by
  refine ⟨?_,?_,by rw [Complex.sub_re,Complex.ofReal_re]⟩
  · have h := Complex.norm_le_abs_re_add_abs_im s
    exact (norm_sub_le _ _).trans (by linarith only [h,hr,hi,hφ y hy])
  rwa [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg]

theorem rowP_bound (h0 : 0 ≤ B) (hφ : ∀ y ∈ Icc (-B) B, ‖φ y‖ ≤ 154) (hr : |s.re| ≤ 47)
    (hi : |s.im| ≤ 0.8) (hX : ‖X‖ ≤ 230) : ‖rowP φ B X s‖ ≤ 7.3e4 := by
  have h₁ : ‖∫ y in (-B)..B, slopeK (s-φ y) (y-s)‖ ≤ 20400*3.55 :=
    window_bound (c := s.re) h0 (by norm_num) fun y hy => by
      obtain ⟨ha,hb,hc⟩ := policy_size hφ hr hi hy
      have := slopeK_quarter ha hb
      rwa [hc] at this
  have h₂ : ‖s-X‖ ≤ 278 := (norm_sub_le _ _).trans (by
    linarith only [Complex.norm_le_abs_re_add_abs_im s,hr,hi,hX])
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
  linarith only [h₁,h₂]

theorem costP_bound (h0 : 0 ≤ B) (hφ : ∀ y ∈ Icc (-B) B, ‖φ y‖ ≤ 154) (hr : |s.re| ≤ 47)
    (hi : |s.im| ≤ 0.8) (hX : ‖X‖ ≤ 60) : ‖costP φ B X s‖ ≤ 8.1e4 := by
  have h₁ : ‖∫ y in (-B)..B, costK (s-φ y) (y-s)‖ ≤ 22500*3.55 :=
    window_bound (c := s.re) h0 (by norm_num) fun y hy => by
      obtain ⟨ha,hb,hc⟩ := policy_size hφ hr hi hy
      have := costK_quarter ha hb
      rwa [hc] at this
  have h₂ : ‖s-X‖ ≤ 108 := (norm_sub_le _ _).trans (by
    linarith only [Complex.norm_le_abs_re_add_abs_im s,hr,hi,hX])
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
  linarith only [h₁,h₃]

/-! ### Omitted observations -/

theorem remote_slope (h0 : 56 ≤ B) (hB : B ≤ 60) (hφ : ∀ y, ‖φ y‖ ≤ 154)
    (hr : |s.re|+14.4 ≤ B) (hi : |s.im| ≤ 0.03) {y : ℝ} (hy : B < |y|) :
    ‖slopeK (s-φ y) (y-s)‖ ≤ 4e-38*Real.exp (B-|y|) ∧
      ‖costK (s-φ y) (y-s)‖ ≤ 4e-38*Real.exp (B-|y|) := by
  have hs := Complex.norm_le_abs_re_add_abs_im s
  have he : ‖s-φ y‖ ≤ 201 := (norm_sub_le _ _).trans (by linarith only [hs,hr,hi,hφ y,hB])
  have ht : ‖(y:ℂ)-s‖ ≤ |y|+47 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hs,hr,hi,hB]
  have hb : ‖bell ((y:ℂ)-s)‖ ≤ 0.401*Real.exp (-((|y|-B+14.4)^2/2)) := by
    have h₁ : s.im^2 ≤ 0.03^2 := sq_le_sq.mpr (by
      rwa [abs_of_pos (by norm_num : (0:ℝ) < 0.03)])
    have h₂ : |y|-B+14.4 ≤ |y-s.re| := by
      linarith only [abs_sub_abs_le_abs_sub y s.re,hr]
    have h₃ : (|y|-B+14.4)^2 ≤ (y-s.re)^2 := by
      rw [←sq_abs (y-_)]
      exact pow_le_pow_left₀ (by linarith only [hy]) h₂ 2
    rw [bell_norm,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_sq]
    have h₄ : Real.exp (-((y-s.re)^2/2)+s.im^2/2) ≤ 1.002*Real.exp (-((|y|-B+14.4)^2/2)) := by
      rw [add_comm,Real.exp_add]
      exact mul_le_mul (small_exp (by linarith only [h₁]))
        (Real.exp_le_exp.mpr (by linarith only [h₃])) (Real.exp_pos _).le (by norm_num)
    have h₅ := Real.exp_pos (-((|y|-B+14.4)^2/2))
    refine (mul_le_mul root_upper h₄ (Real.exp_pos _).le (by norm_num)).trans ?_
    linarith only [h₅]
  have hf := far_point hy (by linarith only [h0]) hB
  have hp : 0 ≤ (|y|+47)*(0.401*Real.exp (-((|y|-B+14.4)^2/2))) := by positivity
  have h₁ := slopeK_bound he ht hb
  have h₂ := costK_bound he hb
  have hE := Real.exp_pos (B-|y|)
  have hE' := Real.exp_pos (-((|y|-B+14.4)^2/2))
  generalize 0.401*Real.exp (-((|y|-B+14.4)^2/2)) = β at hf hp h₁ h₂
  generalize Real.exp (B-|y|) = ρ at hf hE ⊢
  have h₃ : 408*(7e6*((|y|+47)*β)) ≤ 4e-33*ρ := by
    refine le_trans ?_ hf
    have h₄ : 408 ≤ 4*(|y|+46) := by linarith only [hy,h0]
    have h₅ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ 7e6*((|y|+47)*β) by positivity)
    linarith only [h₅]
  have hβ : 0 ≤ β := nonneg_of_mul_nonneg_right hp (by positivity)
  have h₄ : 103*β ≤ (|y|+47)*β := mul_le_mul_of_nonneg_right (by linarith only [hy,h0]) hβ
  constructor
  · refine h₁.trans ?_
    linarith only [h₃,h₄,hE,hβ]
  refine h₂.trans ?_
  linarith only [h₃,h₄,hE,hβ]

theorem window_split {f : ℝ → ℂ} {c : ℝ} (h0 : 0 ≤ B) (hc : Continuous f)
    (hf : ∀ y, B < |y| → ‖f y‖ ≤ c*Real.exp (B-|y|)) :
    Integrable f ∧ ‖(∫ y, f y)-∫ y in (-B)..B, f y‖ ≤ c*2 := by
  have hr : IntegrableOn f (remote B) := by
    refine ((remote_exp h0).1.const_mul c).mono' hc.aestronglyMeasurable ?_
    exact (ae_restrict_iff' (remote_measurable B)).mpr (ae_of_all _ fun y hy =>
      hf y ((remote_mem h0).mp hy))
  have hi : Integrable f := by
    rw [←integrableOn_univ,←union_compl_self (remote B),remote_compl h0]
    exact hr.union hc.continuousOn.integrableOn_Icc
  refine ⟨hi,?_⟩
  have h₁ := integral_add_compl (remote_measurable B) hi
  rw [remote_compl h0,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by linarith only [h0])] at h₁
  rw [←h₁,add_sub_cancel_right]
  exact remote_norm h0 fun y hy => hf y ((remote_mem h0).mp hy)

/-- Rows with all observations differ from the truncated ones by less than 1e-37. -/
theorem row_tail (h0 : 56 ≤ B) (hB : B ≤ 60) (hc : Continuous φ) (hφ : ∀ y, ‖φ y‖ ≤ 154)
    (hr : |s.re|+14.4 ≤ B) (hi : |s.im| ≤ 0.03) :
    ‖(0.04*(s-X)+∫ y : ℝ, slopeK (s-φ y) (y-s))-rowP φ B X s‖ ≤ 1e-37 ∧
      ‖(0.04*(s-X)^2+∫ y : ℝ, costK (s-φ y) (y-s))-costP φ B X s‖ ≤ 1e-37 := by
  have hb : Continuous bell := by unfold bell; fun_prop
  have h₁ : Continuous (fun y : ℝ => slopeK (s-φ y) (y-s)) := by
    unfold slopeK
    have := hb.comp (show Continuous (fun y : ℝ => (y:ℂ)-s) by fun_prop)
    exact ((continuous_const.sub hc).mul (by fun_prop)).mul this
  have h₂ : Continuous (fun y : ℝ => costK (s-φ y) (y-s)) := by
    unfold costK
    have := hb.comp (show Continuous (fun y : ℝ => (y:ℂ)-s) by fun_prop)
    exact ((continuous_const.sub hc).pow 2).mul this
  constructor
  · rw [rowP,add_sub_add_left_eq_sub]
    exact (window_split (by linarith only [h0]) h₁ fun y hy =>
      (remote_slope h0 hB hφ hr hi hy).1).2.trans (by norm_num)
  rw [costP,add_sub_add_left_eq_sub]
  exact (window_split (by linarith only [h0]) h₂ fun y hy =>
    (remote_slope h0 hB hφ hr hi hy).2).2.trans (by norm_num)
end size

end Wits.Gaussian.V14.Interpolation.Extension
