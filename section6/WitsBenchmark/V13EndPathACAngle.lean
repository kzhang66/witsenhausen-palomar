/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def cExponent (X U : ℂ) (y : ℝ) :=
  -(X^2/50) + -(((y:ℂ)-U)^2/2)

theorem im_exponent (X U : ℂ) (y : ℝ) :
    (cExponent X U y).im = -(X.re*X.im)/25 + (y-U.re)*U.im := by
  rw [cExponent,Complex.add_im,Complex.neg_im,Complex.neg_im,
    show (50:ℂ)=((50:ℝ):ℂ) by norm_num,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
    Complex.div_ofReal_im,Complex.div_ofReal_im,pow_two,pow_two,Complex.mul_im,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem phase_im (ht : phaseOk τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    |(cExponent (diskNode i τ x) (signalDisk i τ x) y).im| ≤ 0.595 := by
  obtain ⟨h1,h2,h3,h4,_⟩ := phase_node_bounds ht hx i
  rw [im_exponent]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<25)]
  have hb := mul_le_mul ((Complex.abs_re_le_norm _).trans h1) h2 (abs_nonneg _) (by norm_num)
  have hd := mul_le_mul ((abs_sub y _).trans (add_le_add hy ((Complex.abs_re_le_norm _).trans h3)))
    h4 (abs_nonneg _) (by norm_num)
  linarith only [hb,hd]

theorem cos_ceiling : Real.cos 0.61 < 0.8205 := by
  have hh := (abs_le.mp (Real.sin_bound (show |(0.305:ℝ)| ≤ 1 by
    rw [abs_of_pos (by norm_num : (0:ℝ)<0.305)];norm_num))).1
  rw [abs_of_pos (by norm_num : (0:ℝ)<0.305)] at hh
  rw [show (0.61:ℝ)=2*0.305 by norm_num,Real.cos_two_mul]
  have hs := Real.sin_sq_add_cos_sq 0.305
  nlinarith only [hh,hs]

theorem arg_sufficient (h : 0.8205*‖Z‖ ≤ Z.re) : |Z.arg| < 0.61 := by
  by_cases hz : Z = 0
  · rw [hz,Complex.arg_zero,abs_zero];norm_num
  have hp := norm_pos_iff.mpr hz
  have hh : 0.8205 ≤ Real.cos |Z.arg| := by
    rw [Real.cos_abs,Complex.cos_arg hz]
    exact (le_div_iff₀ hp).mpr h
  by_contra! hn
  have he := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ)≤0.61)
    (Complex.abs_arg_le_pi Z) hn
  linarith only [hh,he,cos_ceiling]

end Wits.Gaussian.V13.FixedPath
