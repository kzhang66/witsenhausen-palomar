/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Arc

@[expose] public section

/-! Claim E.18. The arc and wide analogues of V14TrialLocalCurve: each panel residual
extends holomorphically to its closed Bernstein ellipse with the size 1e15, and the
omitted observations satisfy the `Removed` estimate with 1e-30. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Bernstein.Tables

/-- Position of the elliptic coordinate. -/
theorem jouk_parts {z : ℂ} {r : ℝ} (hz : ‖z‖ ∈ Icc 1 r) :
    |(jouk z).re| ≤ (r+r⁻¹)/2 ∧ |(jouk z).im| ≤ (r-r⁻¹)/2 := by
  obtain ⟨h₁,h₂⟩ := hz
  have hp : 0 < ‖z‖ := one_pos.trans_le h₁
  have hr : 0 < r := hp.trans_le h₂
  have hn : Complex.normSq z = ‖z‖^2 := (Complex.sq_norm z).symm
  have hi : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
  have hj : 0 < ‖z‖⁻¹ := inv_pos.mpr hp
  have hrj : 0 < r⁻¹ := inv_pos.mpr hr
  have hi' : r⁻¹ ≤ ‖z‖⁻¹ := inv_anti₀ hp h₂
  have e₁ : (jouk z).re = z.re*(1+(‖z‖⁻¹)^2)/2 := by
    rw [jouk,Complex.div_ofNat_re,Complex.add_re,Complex.inv_re,hn]
    field_simp
  have e₂ : (jouk z).im = z.im*(1-(‖z‖⁻¹)^2)/2 := by
    rw [jouk,Complex.div_ofNat_im,Complex.add_im,Complex.inv_im,hn]
    field_simp
    ring
  have hm : ‖z‖*‖z‖⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hq : (‖z‖⁻¹)^2 ≤ 1 := pow_le_one₀ hj.le hi
  have hs : r+r⁻¹-(‖z‖+‖z‖⁻¹) = (r-‖z‖)*(1-r⁻¹*‖z‖⁻¹) := by
    field_simp
    ring
  have hb : r⁻¹*‖z‖⁻¹ ≤ 1 := mul_le_one₀ (hi'.trans hi) hj.le hi
  have hk : 0 ≤ (r-‖z‖)*(1-r⁻¹*‖z‖⁻¹) :=
    mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hb)
  constructor
  · rw [e₁,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 1+(‖z‖⁻¹)^2),abs_two]
    have h₃ : |z.re| * (1+(‖z‖⁻¹)^2) ≤ ‖z‖*(1+(‖z‖⁻¹)^2) :=
      mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (by positivity)
    have h₄ : ‖z‖*(1+(‖z‖⁻¹)^2) = ‖z‖+‖z‖⁻¹ := by
      rw [mul_add,mul_one,sq,←mul_assoc,hm,one_mul]
    linarith only [h₃,h₄,hs,hk]
  rw [e₂,abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq),abs_two]
  have h₃ : |z.im| * (1-(‖z‖⁻¹)^2) ≤ ‖z‖*(1-(‖z‖⁻¹)^2) :=
    mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (sub_nonneg.mpr hq)
  have h₄ : ‖z‖*(1-(‖z‖⁻¹)^2) = ‖z‖-‖z‖⁻¹ := by
    rw [mul_sub,mul_one,sq,←mul_assoc,hm,one_mul]
  linarith only [h₃,h₄,hi',h₂]

/-- An affine image of the ellipse in a box of phases. -/
theorem jouk_box {z : ℂ} {r a b p q P Q : ℝ} (hz : ‖z‖ ∈ Icc 1 r) (hb : 0 ≤ b)
    (hP : (r+r⁻¹)/2 ≤ P) (hQ : (r-r⁻¹)/2 ≤ Q) (h₁ : |a|+b*P < p) (h₂ : b*Q < q) :
    (a:ℂ)+b*jouk z ∈ box p q := by
  obtain ⟨hr,hi⟩ := jouk_parts hz
  constructor
  · rw [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul]
    refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add le_rfl ?_) h₁)
    rw [abs_mul,abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (hr.trans hP) hb
  rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add,abs_mul,abs_of_nonneg hb]
  exact (mul_le_mul_of_nonneg_left (hi.trans hQ) hb).trans_lt h₂

/-- The size of the sine in a strip. -/
theorem sine_bound {w : ℂ} (hw : |w.im| ≤ 1/2) : ‖Complex.sin w‖ ≤ 2 := by
  have h₀ : Real.exp (1/2) ≤ 2 := by
    have h := Real.exp_bound' (x := 1/2) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine h.trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h₁ : ‖Complex.exp (-w*Complex.I)‖ ≤ 2 := by
    rw [Complex.norm_exp]
    refine (Real.exp_le_exp.mpr ?_).trans h₀
    simp only [Complex.mul_re,Complex.neg_re,Complex.I_re,Complex.neg_im,Complex.I_im]
    linarith only [(abs_le.mp hw).2]
  have h₂ : ‖Complex.exp (w*Complex.I)‖ ≤ 2 := by
    rw [Complex.norm_exp]
    refine (Real.exp_le_exp.mpr ?_).trans h₀
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im]
    linarith only [(abs_le.mp hw).1]
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat]
  have h₃ := norm_sub_le (Complex.exp (-w*Complex.I)) (Complex.exp (w*Complex.I))
  linarith only [h₁,h₂,h₃]

/-! ### The twelve-cell arc -/

/-- The phase variable of the arc tables and its complex form. -/
def arcX (θ : ℝ) : ℝ := 2*θ/pin-1
def arcPoint (c h : ℝ) (τ : ℂ) : ℂ := (arcX c:ℂ)+((2*h/pin:ℝ):ℂ)*τ
/-- The comparison force in the phase variable. -/
def waveC (x : ℂ) : ℂ := (-2.24e-7:ℂ)*Complex.sin ((Real.pi:ℂ)/2*(x+1))
/-- The residual of one arc panel on complex phases, and its real values. -/
def arcResidual (c h : ℝ) (τ : ℂ) : ℂ :=
  arcTrial.shape.force 56 (arcPoint c h τ)-waveC (arcPoint c h τ)
def arcReal (θ : ℝ) : ℝ := (arcTrial.shape.force 56 (arcX θ)).re-force12 θ

theorem pin_pos : 0 < pin := by norm_num [pin]

theorem arc_point_real (c h τ : ℝ) : arcPoint c h τ = (arcX (c+h*τ):ℂ) := by
  rw [arcPoint,←Complex.ofReal_mul,←Complex.ofReal_add,arcX,arcX]
  congr 1
  ring

theorem wave_real (θ : ℝ) : waveC (arcX θ) = (force12 θ:ℂ) := by
  have h : (Real.pi:ℂ)/2*((arcX θ:ℂ)+1) = ((Real.pi/pin*θ:ℝ):ℂ) := by
    rw [arcX]
    push_cast
    ring
  rw [waveC,h,←Complex.ofReal_sin,force12]
  push_cast
  norm_num

/-- `ht` of `first_data` and `extended_data`. -/
theorem arc_values (c h t : ℝ) :
    arcReal (c+h*Real.cos t) = (arcResidual c h (Real.cos t)).re := by
  rw [arcResidual,arc_point_real,wave_real,Complex.sub_re,Complex.ofReal_re,arcReal]

/-- `hf` of `first_data` and `extended_data`, for every panel in the arc box. -/
theorem arc_ellipse {c h : ℝ} (hh : 0 ≤ h) (h₁ : |arcX c|+2*h/pin*1.40834 < 1.06)
    (h₂ : 2*h/pin*0.99167 < 0.0445) : Ellipse 1e15 2.4 (arcResidual c h) := by
  have hb : 0 ≤ 2*h/pin := div_nonneg (by linarith only [hh]) pin_pos.le
  have hin (z : ℂ) (hz : ‖z‖ ∈ Icc (1:ℝ) 2.4) : arcPoint c h (jouk z) ∈ box 1.06 0.0445 :=
    jouk_box hz hb (by norm_num) (by norm_num) h₁ h₂
  refine ⟨by norm_num,fun z hz => ?_,fun z hz => ?_⟩
  · have hd : DifferentiableAt ℂ (fun x => arcTrial.shape.force 56 x-waveC x)
        (arcPoint c h (jouk z)) := by
      refine ((arc_good.force_diff).differentiableAt
        ((box_open _ _).mem_nhds (hin z hz))).sub ?_
      unfold waveC
      fun_prop
    exact hd.comp (jouk z) (show DifferentiableAt ℂ (arcPoint c h) (jouk z) by
      unfold arcPoint; fun_prop)
  have hi := hin z ⟨by rw [hz]; norm_num,hz.le⟩
  have h₃ := arc_good.force_bound hi
  have h₄ : ‖waveC (arcPoint c h (jouk z))‖ ≤ 1 := by
    have h₅ : |((Real.pi:ℂ)/2*(arcPoint c h (jouk z)+1)).im| ≤ 1/2 := by
      have h₆ : ((Real.pi:ℂ)/2*(arcPoint c h (jouk z)+1)).im =
          Real.pi/2*(arcPoint c h (jouk z)).im := by
        rw [show (Real.pi:ℂ)/2 = ((Real.pi/2:ℝ):ℂ) by push_cast; rfl,Complex.im_ofReal_mul,
          Complex.add_im,Complex.one_im,add_zero]
      rw [h₆,abs_mul,abs_of_pos (by positivity)]
      have h₇ := mul_le_mul (by linarith only [Real.pi_le_four] : Real.pi/2 ≤ 2) hi.2.le
        (abs_nonneg _) (by norm_num)
      exact h₇.trans (by norm_num)
    rw [waveC,norm_mul]
    have h₈ : ‖(-2.24e-7:ℂ)‖ = 2.24e-7 := by rw [norm_neg]; norm_num
    rw [h₈]
    linarith only [sine_bound h₅]
  refine (norm_sub_le _ _).trans ((add_le_add h₃ h₄).trans (by norm_num))

theorem original_ellipse {i : ℕ} (hi : i < 28) :
    Ellipse 1e15 2.4 (arcResidual (center12 i) span12) := by
  have hv : (i:ℝ) ≤ 27 := by exact_mod_cast Nat.le_of_lt_succ hi
  have hp := pin_pos.ne'
  have h₁ : arcX (center12 i) = (i+1/2)/14-1 := by
    rw [arcX,center12]
    field_simp
    ring
  have h₂ : 2*span12/pin = 0.625/14 := by
    rw [span12]
    field_simp
    ring
  refine arc_ellipse (by norm_num [span12,pin]) ?_ (by rw [h₂]; norm_num)
  rw [h₁,h₂]
  have h₃ : |((i:ℝ)+1/2)/14-1| ≤ 27/28 := by
    rw [abs_le]
    constructor <;> linarith only [hv,Nat.cast_nonneg (α := ℝ) i]
  norm_num at h₃ ⊢
  linarith only [h₃]

theorem extended_ellipse : Ellipse 1e15 2.4 (arcResidual (pin+0.035) 0.04375) := by
  refine arc_ellipse (by norm_num) ?_ (by norm_num [pin])
  rw [arcX,abs_of_pos (by norm_num [pin])]
  norm_num [pin]

theorem arc_close {θ : ℝ} (hθ : |arcX θ| < 1.05) :
    |(arcFamily (arcX θ)).continuousForce-force12 θ-arcReal θ| ≤ 1e-32 := by
  have h₁ := (Complex.abs_re_le_norm _).trans (arc_omitted hθ).1
  rw [Complex.sub_re,Complex.ofReal_re] at h₁
  rw [arcReal]
  convert h₁ using 2
  ring

/-- `hq` of `first_data` and `extended_data` from the evaluator's force. -/
theorem arc_sample {θ w v : ℝ} (hθ : |arcX θ| < 1.05)
    (hw : |w-(arcFamily (arcX θ)).continuousForce| ≤ 3e-23) (hv : v = w-force12 θ) :
    |arcReal θ-v| ≤ 1e-21 := by
  have h₁ := arc_close hθ
  rw [abs_le] at *
  constructor <;> linarith only [h₁.1,h₁.2,hw.1,hw.2,hv]

/-- The omitted part, from the exact first variation of the cost. -/
theorem arc_removed {J : ℝ → ℝ} {θ : ℝ} (hθ : |arcX θ| < 1.05)
    (hJ : ∀ᶠ t in 𝓝 θ, HasDerivAt J (arcFamily (arcX t)).continuousForce t) :
    Removed J force12 arcReal θ 1e-30 := by
  obtain ⟨-,e,he,hd⟩ := arc_omitted hθ
  have hx : HasDerivAt arcX (2/pin) θ := by
    have h := (((hasDerivAt_id θ).const_mul 2).div_const pin).sub_const 1
    rw [mul_one] at h
    exact h
  have h₁ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (arcX θ) hd
  have h₂ : HasDerivAt (fun t : ℝ => (((arcFamily (arcX t)).continuousForce:ℂ)-
      arcTrial.shape.force 56 (arcX t)).re) (e.re*(2/pin)) θ :=
    HasDerivAt.comp (h := arcX) θ (h₂ := fun x : ℝ =>
      (((arcFamily x).continuousForce:ℂ)-arcTrial.shape.force 56 x).re) h₁ hx
  refine ⟨e.re*(2/pin),?_,h₂.congr_of_eventuallyEq ?_⟩
  · rw [abs_mul,abs_of_pos (by norm_num [pin] : 0 < 2/pin)]
    have h₃ := mul_le_mul ((Complex.abs_re_le_norm e).trans he)
      (by norm_num [pin] : 2/pin ≤ 1) (by norm_num [pin]) (by norm_num)
    exact h₃.trans (by norm_num)
  filter_upwards [hJ] with t ht
  rw [ht.deriv,arcReal,Complex.sub_re,Complex.ofReal_re]
  ring

theorem arc_range {θ : ℝ} (h : θ ∈ Icc 0 (pin+0.07)) : |arcX θ| < 1.05 := by
  have h₁ : 0 ≤ 2*θ/pin := div_nonneg (by linarith only [h.1]) pin_pos.le
  have h₂ : 2*θ/pin ≤ 2.045 := by
    rw [div_le_iff₀ pin_pos]
    have := h.2
    norm_num [pin] at this ⊢
    linarith only [this]
  rw [arcX,abs_lt]
  constructor <;> linarith only [h₁,h₂]

/-! ### The wide thirteen-cell family -/

def wideX (θ : ℝ) : ℝ := (θ-pin)/0.16
def widePoint (c : ℝ) (τ : ℂ) : ℂ := (wideX c:ℂ)+((0.625:ℝ):ℂ)*τ
/-- The residual of a wide panel of half-width 0.10. -/
def wideResidual (c : ℝ) (τ : ℂ) : ℂ :=
  wideTrial.shape.force 60 (widePoint c τ)-3.404e-8*widePoint c τ
/-- The same text as `Bernstein.read c (wideResidual c)`. -/
def wideReal (c x : ℝ) : ℝ := (wideResidual c (((x-c)/0.10:ℝ):ℂ)).re

theorem wide_point_real (c τ : ℝ) : widePoint c τ = (wideX (c+0.10*τ):ℂ) := by
  rw [widePoint,←Complex.ofReal_mul,←Complex.ofReal_add,wideX,wideX]
  congr 1
  ring

theorem wide_at (c x : ℝ) :
    wideReal c x = (wideTrial.shape.force 60 (wideX x)).re-force13 x := by
  have h : c+0.10*((x-c)/0.10) = x := by ring
  have h₁ : (3.404e-8:ℂ)*(wideX x:ℂ) = (force13 x:ℂ) := by
    rw [show (3.404e-8:ℂ) = ((3.404e-8:ℝ):ℂ) by norm_num,←Complex.ofReal_mul,force13,wideX]
    congr 1
    ring
  rw [wideReal,wideResidual,wide_point_real,h,h₁,Complex.sub_re,Complex.ofReal_re]

theorem wide_value (c t : ℝ) : (wideResidual c (Real.cos t)).re =
    (wideTrial.shape.force 60 (wideX (c+0.10*Real.cos t))).re-force13 (c+0.10*Real.cos t) := by
  rw [←wide_at c,wideReal]
  congr 4
  ring

/-- `hf` of `wide_data`. -/
theorem wide_ellipse {c : ℝ} (hc : |c-pin| ≤ 0.06) : Ellipse 1e15 1.9 (wideResidual c) := by
  have hx : |wideX c| ≤ 0.375 := by
    rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
    exact hc.trans (by norm_num)
  have hin (z : ℂ) (hz : ‖z‖ ∈ Icc (1:ℝ) 1.9) : widePoint c (jouk z) ∈ box 1.134 0.43 :=
    jouk_box (P := 1.21316) (Q := 0.68685) hz (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hx]) (by norm_num)
  refine ⟨by norm_num,fun z hz => ?_,fun z hz => ?_⟩
  · have hd : DifferentiableAt ℂ (fun x => wideTrial.shape.force 60 x-3.404e-8*x)
        (widePoint c (jouk z)) := by
      refine ((wide_good.force_diff).differentiableAt
        ((box_open _ _).mem_nhds (hin z hz))).sub ?_
      fun_prop
    exact hd.comp (jouk z) (show DifferentiableAt ℂ (widePoint c) (jouk z) by
      unfold widePoint; fun_prop)
  have hi := hin z ⟨by rw [hz]; norm_num,hz.le⟩
  have h₃ := wide_good.force_bound hi
  have h₄ := box_norm (A := 1.22) (by norm_num) (by norm_num) hi
  have h₅ : ‖(3.404e-8:ℂ)*widePoint c (jouk z)‖ ≤ 1 := by
    rw [norm_mul,show ‖(3.404e-8:ℂ)‖ = (3.404e-8:ℝ) by norm_num]
    linarith only [h₄]
  exact (norm_sub_le _ _).trans ((add_le_add h₃ h₅).trans (by norm_num))

theorem wide_close {θ : ℝ} (hθ : |wideX θ| < 1.13) (c : ℝ) :
    |(wideFamily (wideX θ)).continuousForce-force13 θ-wideReal c θ| ≤ 1e-32 := by
  have h₁ := (Complex.abs_re_le_norm _).trans (wide_omitted hθ).1
  rw [Complex.sub_re,Complex.ofReal_re] at h₁
  rw [wide_at]
  convert h₁ using 2
  ring

/-- `hq` of `wide_data` from the evaluator's force. -/
theorem wide_sample {c t w v : ℝ} (ht : |wideX (c+0.10*Real.cos t)| < 1.13)
    (hw : |w-(wideFamily (wideX (c+0.10*Real.cos t))).continuousForce| ≤ 3e-23)
    (hv : v = w-force13 (c+0.10*Real.cos t)) :
    |(wideResidual c (Real.cos t)).re-v| ≤ 1e-18+1e-21 := by
  have h₁ := wide_close ht c
  rw [wide_at,←wide_value c t] at h₁
  rw [abs_le] at *
  constructor <;> linarith only [h₁.1,h₁.2,hw.1,hw.2,hv]

/-- `hd` of `wide_data`, from the exact first variation of the cost. -/
theorem wide_removed {J : ℝ → ℝ} {c θ : ℝ} (hθ : |wideX θ| < 1.13)
    (hJ : ∀ᶠ t in 𝓝 θ, HasDerivAt J (wideFamily (wideX t)).continuousForce t) :
    Removed J force13 (wideReal c) θ 1e-30 := by
  obtain ⟨-,e,he,hd⟩ := wide_omitted hθ
  have hx : HasDerivAt wideX (1/0.16) θ :=
    ((hasDerivAt_id θ).sub_const pin).div_const 0.16
  have h₁ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (wideX θ) hd
  have h₂ : HasDerivAt (fun t : ℝ => (((wideFamily (wideX t)).continuousForce:ℂ)-
      wideTrial.shape.force 60 (wideX t)).re) (e.re*(1/0.16)) θ :=
    HasDerivAt.comp (h := wideX) θ (h₂ := fun x : ℝ =>
      (((wideFamily x).continuousForce:ℂ)-wideTrial.shape.force 60 x).re) h₁ hx
  refine ⟨e.re*(1/0.16),?_,h₂.congr_of_eventuallyEq ?_⟩
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/0.16)]
    have h₃ := mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm e).trans he)
      (by norm_num : (0:ℝ) ≤ 1/0.16)
    exact h₃.trans (by norm_num)
  filter_upwards [hJ] with t ht
  rw [ht.deriv,wide_at,Complex.sub_re,Complex.ofReal_re]
  ring

theorem wide_range {θ : ℝ} (h : |θ-pin| ≤ 0.17) : |wideX θ| < 1.13 := by
  rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_lt_iff₀ (by norm_num)]
  exact h.trans_lt (by norm_num)

end Wits.Gaussian.V14.Interpolation.Extension
