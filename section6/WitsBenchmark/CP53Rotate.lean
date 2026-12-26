/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP52Finite_T_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V11 Flow
open Complex (I)
set_option maxRecDepth 36000
set_option maxHeartbeats 26000000
set_option autoImplicit false
set_option Elab.async false
variable {τ Z L : ℂ} {x y a : ℝ}

def rotateAt (τ : ℂ) (y : ℝ) := Complex.exp (-((y*τ.im:ℝ):ℂ)*I)

theorem rotate_norm (τ : ℂ) (y : ℝ) : ‖rotateAt τ y‖ = 1 := by
  simp [rotateAt,Complex.norm_exp,Complex.mul_re]

theorem large_exponent (ht : phaseLarge τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    |(-((y*τ.im:ℝ):ℂ)*I + cExponent (diskNode i τ x) (signalDisk i τ x) y).im| ≤ 0.94 := by
  obtain ⟨h₁,h₂⟩ := large_node ht hx i
  obtain ⟨h₃,h₄⟩ := large_imag ht hx i
  have hv := (Complex.abs_re_le_norm _).trans (large_profile ht hx i)
  have hh : |(diskNode i τ x).re*(diskNode i τ x).im| ≤ 50*0.0141 := by
    rw [abs_mul];exact mul_le_mul ((Complex.abs_re_le_norm _).trans h₁) h₂ (abs_nonneg _) (by norm_num)
  have hu : |(signalDisk i τ x).re*(signalDisk i τ x).im| ≤ 45*0.0146 := by
    rw [abs_mul];exact mul_le_mul hv h₄ (abs_nonneg _) (by norm_num)
  have hw : |y*((signalDisk i τ x).im-τ.im)| ≤ 60*0.0041 := by
    rw [abs_mul];exact mul_le_mul hy h₃ (abs_nonneg _) (by norm_num)
  rw [Complex.add_im,Complex.mul_im,Complex.neg_re,Complex.ofReal_re,Complex.I_re,
    Complex.I_im,mul_zero,add_zero,mul_one,im_exponent,abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hu).1,
    (abs_le.mp hu).2,(abs_le.mp hw).1,(abs_le.mp hw).2]

theorem rotated_sector (ha : 6.58 ≤ a) (hl : ‖L-(a:ℂ)‖ ≤ 0.0141) (hz : |Z.im| ≤ 0.94) :
    0.5*‖L*Complex.exp Z‖ ≤ (L*Complex.exp Z).re := by
  let w := Complex.exp Z
  have hh : 0.55*‖w‖ ≤ w.re := by
    unfold w
    rw [Complex.exp_re,Complex.norm_exp,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at h
    linarith only [h,Real.one_sub_sq_div_two_le_cos (x:=Z.im)]
  have hp : 0 ≤ a := by linarith only [ha]
  have hn : ‖L‖ ≤ 1.003*a := by
    have ht := (norm_sub_norm_le L (a:ℂ)).trans hl
    rw [Complex.norm_of_nonneg hp] at ht
    linarith only [ht,ha]
  have hd : |(L*w).re-a*w.re| ≤ 0.003*a*‖w‖ := by
    rw [←Complex.re_ofReal_mul,←Complex.sub_re,←sub_mul]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl,ha]) (norm_nonneg _)
  change 0.5*‖L*w‖ ≤ (L*w).re
  rw [norm_mul]
  linarith only [(abs_le.mp hd).1,mul_le_mul_of_nonneg_left hh hp,
    mul_le_mul_of_nonneg_right hn (norm_nonneg w),mul_nonneg hp (norm_nonneg w)]

theorem rotated_kernel (ht : phaseLarge τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    0.5*‖phaseKernel i τ y x‖ ≤ (rotateAt τ y*phaseKernel i τ y x).re ∧
      0 < ‖phaseKernel i τ y x‖ := by
  have hl := large_span ht i
  have hp := (lengths phase_origin i).1
  have hg : diskLength i τ ≠ 0 := by
    intro h
    rw [h,zero_sub,norm_neg,Complex.norm_of_nonneg (by linarith only [hp] : 0 ≤ phaseLength pinned i)] at hl
    linarith only [hl,hp]
  constructor
  · have hh := rotated_sector hp.le hl (large_exponent ht hx hy i)
    rw [Complex.exp_add,mul_left_comm] at hh
    have hw := rotate_norm τ y
    rw [phaseKernel_split,mul_left_comm (rotateAt τ y),Complex.re_ofReal_mul,norm_mul,
      Complex.norm_of_nonneg (by positivity : (0:ℝ) ≤ unitFactor^2/10),mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change 0.5*‖rotateAt τ y*_‖ ≤ (rotateAt τ y*_).re at hh
    rw [norm_mul (rotateAt τ y),hw,one_mul] at hh
    exact hh
  rw [phaseKernel_split]
  exact norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (by have := norm_pos; positivity)) (mul_ne_zero hg (Complex.exp_ne_zero _)))

theorem rotated_cell (ht : phaseLarge τ) (hy : |y| ≤ 60) (i : Fin 13) :
    0 < (rotateAt τ y * phaseBlend false (phaseKernel i τ y)).re ∧
    ‖phaseBlend false (fun x => phaseKernel i τ y x * signalDisk i τ x)‖ ≤
      90*(rotateAt τ y * phaseBlend false (phaseKernel i τ y)).re := by
  have hf := phase_kernel_cont i τ y
  have hg := hf.fun_mul (phase_signal_cont i τ)
  have hk := (continuous_const (y:=rotateAt τ y)).fun_mul hf
  have hr := Complex.continuous_re.comp hk
  have hab : (-1:ℝ) < 1 := by norm_num
  have hp (x : ℝ) (hx : |x| ≤ 1) : 0 < (rotateAt τ y*phaseKernel i τ y x).re :=
    (mul_pos (by norm_num : (0:ℝ) < 0.5) (rotated_kernel ht hx hy i).2).trans_le
      (rotated_kernel ht hx hy i).1
  simp only [phaseBlend,Bool.false_eq_true,if_false]
  rw [←intervalIntegral.integral_const_mul,phase_re hk]
  constructor
  · exact intervalIntegral.integral_pos hab hr.continuousOn
      (fun x hx => (hp x (abs_le.mpr ⟨hx.1.le,hx.2⟩)).le) ⟨0,by norm_num,hp 0 (by norm_num)⟩
  rw [←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans
    (intervalIntegral.integral_mono_on hab.le (hg.norm.intervalIntegrable _ _)
      ((continuous_const.fun_mul hr).intervalIntegrable _ _) ?_)
  intro x hx
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (large_profile ht (abs_le.mpr hx) i) (norm_nonneg _)).trans ?_
  linarith only [(rotated_kernel ht (abs_le.mpr hx) hy i).1]

theorem rotated_receiver (ht : phaseLarge τ) (hy : |y| ≤ 60) :
    phaseDen false τ y ≠ 0 ∧ ‖phaseReceiver false τ y‖ ≤ 90 := by
  have hp : 0 < (rotateAt τ y*phaseDen false τ y).re := by
    rw [phaseDen,Finset.mul_sum,Complex.re_sum]
    exact Finset.sum_pos (fun i _ => (rotated_cell ht hy i).1) Finset.univ_nonempty
  have hn : phaseDen false τ y ≠ 0 := by
    intro h;rw [h,mul_zero,Complex.zero_re] at hp;exact lt_irrefl _ hp
  refine ⟨hn,?_⟩
  rw [phaseReceiver,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
  have he : (rotateAt τ y*phaseDen false τ y).re ≤ ‖phaseDen false τ y‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,rotate_norm,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [phaseNum,phaseDen,Finset.mul_sum,Complex.re_sum,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (rotated_cell ht hy i).2)

theorem large_regular (ht : phaseLarge τ) : regularPhase false τ :=
  fun _ hy => (rotated_receiver ht hy).1

end Wits.Gaussian.V13.FixedPath.WideSample
end
