/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhaseEllipseModes
public import WitsBenchmark.V13EndPathKOutside_M

@[expose] public section

/-! ### V14PhaseEllipseIntegral -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

def response (a : ℂ) (j k : ℕ) (t : ℝ) :=
  a*T j (jouk (circle6 t))*mode (-k) t

theorem resolve (a : ℂ) (j k : ℕ) (t : ℝ) :
    response a j k t =
      a*((6:ℂ)^j/2)*mode (j + -(k:ℤ)) t +
      a*(((6:ℂ)^j)⁻¹/2)*mode (-(j:ℤ) + -(k:ℤ)) t := by
  rw [response,liftT j (circle_pos t),(circle_pow j t).1,(circle_pow j t).2,
    ←mode_add,←mode_add]
  ring

theorem response_cont (a : ℂ) (j k : ℕ) : Continuous (response a j k) := by
  simp_rw [show response a j k = _ from funext (resolve a j k)]
  exact (continuous_const.mul (mode_cont _)).add (continuous_const.mul (mode_cont _))

def alpha (k : ℕ) : ℝ := if k = 0 then 1 else 6^k/2

theorem response_integral (a : ℂ) (j k : ℕ) :
    (∫ t in (0:ℝ)..2*Real.pi, response a j k t) =
    if j=k then a * alpha k * ((2*Real.pi:ℝ):ℂ) else 0 := by
  simp_rw [resolve]
  erw [intervalIntegral.integral_add
    ((continuous_const.mul (mode_cont _)).intervalIntegrable _ _)
    ((continuous_const.mul (mode_cont _)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    mode_integral,mode_integral]
  by_cases h : j = k
  · subst j
    by_cases hk : k=0
    · subst k
      simp [alpha]
      ring
    have he : -(k:ℤ) + -(k:ℤ) ≠ 0 := by omega
    simp [alpha,hk,he]
  have h₁ : (j:ℤ) + -(k:ℤ) ≠ 0 := by omega
  have h₂ : -(j:ℤ) + -(k:ℤ) ≠ 0 := by omega
  simp [h,h₁,h₂]

variable {P : ℂ → ℂ} {a : ℕ → ℂ} {N k : ℕ} {B : ℝ}

theorem coeff_integral (hp : ∀ z, P z = ∑ j ∈ Finset.range N, a j*T j z)
    (hk : k < N) :
    (∫ t in (0:ℝ)..2*Real.pi, P (jouk (circle6 t))*mode (-k) t) =
    a k * alpha k * ((2*Real.pi:ℝ):ℂ) := by
  simp only [hp,Finset.sum_mul]
  change (∫ t in (0:ℝ)..2*Real.pi, ∑ j ∈ Finset.range N, response (a j) j k t) = _
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => (response_cont (a j) j k).intervalIntegrable _ _)]
  simp [response_integral,hk]

theorem coefficient (hp : ∀ z, P z = ∑ j ∈ Finset.range N, a j*T j z)
    (hb : ∀ t, ‖P (jouk (circle6 t))‖ ≤ B)
    (hk : k < N) : ‖a k‖ ≤ 2*B*((6:ℝ)⁻¹)^k := by
  have hh : ‖a k * alpha k * ((2*Real.pi:ℝ):ℂ)‖ ≤ B*|(2*Real.pi:ℝ)-0| := by
    rw [←coeff_integral hp hk]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t _
    rw [norm_mul,mode_norm,mul_one]
    exact hb t
  have ha : 6^k/2 ≤ alpha k := by
    rw [alpha];split
    next h => rw [h];norm_num
    exact le_rfl
  have h0 : 0 < alpha k := lt_of_lt_of_le (by positivity) ha
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,sub_zero,abs_of_pos Real.two_pi_pos,abs_of_pos h0] at hh
  have he := le_of_mul_le_mul_right hh Real.two_pi_pos
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < (6:ℝ)^k)]
  linarith only [he,mul_le_mul_of_nonneg_left ha (norm_nonneg (a k))]

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/-! ### V14PhaseEllipseMap -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

theorem wide_radius (t : ℝ) : ‖jouk (circle6 t)‖ ≤ 37/12 := by
  rw [jouk,norm_div]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_inv,circle_norm]
  norm_num

theorem narrow_radius (t : ℝ) : |(jouk (circle6 t)).im| ≤ 35/12 := by
  have he : (jouk (circle6 t)).im = 35/12*(mode 1 t).im := by
    rw [jouk,circle6,mul_inv,Complex.inv_eq_conj (mode_norm 1 t)]
    rw [show (6:ℂ) = ((6:ℝ):ℂ) by norm_num,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      ←Complex.ofReal_inv,Complex.div_ofReal_im]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.conj_im]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<35/12)]
  exact mul_le_of_le_one_right (by norm_num)
    ((Complex.abs_im_le_norm _).trans_eq (mode_norm 1 t))

variable {a b : ℝ}

def affine (a b : ℝ) (z : ℂ) := (((b-a)/2:ℝ):ℂ)*z+(((b+a)/2:ℝ):ℂ)

theorem affine_bounds (ha : a < b) (hl : b-a < 9.044) (t : ℝ) :
    |(affine a b (jouk (circle6 t))).im| < 13.3 ∧
    a-9.5 < (affine a b (jouk (circle6 t))).re ∧
    (affine a b (jouk (circle6 t))).re < b+9.5 := by
  have hp : 0 < (b-a)/2 := by linarith
  simp only [affine,Complex.add_im,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,abs_mul,abs_of_pos hp]
  have hm := mul_le_mul_of_nonneg_left (narrow_radius t) hp.le
  obtain ⟨hx,hy⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans (wide_radius t))
  have hs := mul_le_mul_of_nonneg_left hx hp.le
  have hu := mul_le_mul_of_nonneg_left hy hp.le
  refine ⟨?_,?_,?_⟩ <;> linarith only [hl,hm,hs,hu]

def back (a b : ℝ) (z : ℂ) := 2*(z-a)/(↑(b-a):ℂ)-1

theorem back_radius (hl : 6.58 < b-a) {r s : ℝ} (hr : |r| ≤ 0.002)
    (hs : |s| ≤ 0.002) (t : ℝ) :
    ‖back a b (affine (a+r) (b+s) (jouk (circle6 t)))‖ < 3.10 := by
  have hp : 0 < b-a := by linarith
  have hd : (((b-a:ℝ):ℂ)) ≠ 0 := by exact_mod_cast hp.ne'
  let z := jouk (circle6 t)
  have he : back a b (affine (a+r) (b+s) z) =
      z+((((s-r:ℝ):ℂ)*z+((s+r:ℝ):ℂ))/((b-a:ℝ):ℂ)) := by
    rw [back,affine]
    push_cast at hd ⊢
    field_simp
    ring
  have hr' := (abs_sub s r).trans (add_le_add hs hr)
  have hs' := (abs_add_le s r).trans (add_le_add hs hr)
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have h₁ : ‖((s-r:ℝ):ℂ)*z+((s+r:ℝ):ℂ)‖ ≤ (0.002+0.002)*(37/12)+(0.002+0.002) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hr' (wide_radius t) (norm_nonneg _) (by norm_num)) hs'
  have h₂ : ‖((s-r:ℝ):ℂ)*z+((s+r:ℝ):ℂ)‖/(b-a) ≤ 0.01 := by
    rw [div_le_iff₀ hp]
    linarith only [h₁,hl]
  exact (add_le_add (wide_radius t) h₂).trans_lt (by norm_num)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
