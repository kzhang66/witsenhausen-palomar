/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABFar

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}

def cWeight (m U : ι → ℝ) (z : ℂ) (j : ι) := (m j:ℂ)*complexPhi (z-U j)
def cDensity (m U : ι → ℝ) (z : ℂ) := ∑ j, cWeight m U z j
def cMoment (m U : ι → ℝ) (z : ℂ) := ∑ j, cWeight m U z j * (U j:ℂ)
def cReceiver (m U : ι → ℝ) (z : ℂ) := cMoment m U z / cDensity m U z
def tiltRotation (x a t : ℝ) := Complex.exp (((x-a)*t:ℝ)*I)

theorem cWeight_norm (h : StripData m U) (z : ℂ) (j : ι) :
    ‖cWeight m U z j‖ = rWeight m U z.re j*Real.exp (z.im^2/2) := by
  rw [cWeight,norm_mul,Complex.norm_of_nonneg (h.positive j).le,exact_envelope,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    rWeight,mul_assoc]

theorem rotate_gauss (z : ℂ) (a u : ℝ) :
    (tiltRotation z.re a z.im * complexPhi (z-u)).re =
      gauss (z.re-u)*Real.exp (z.im^2/2)*Real.cos ((u-a)*z.im) := by
  let v : ℂ := z-u
  have hv : v.re = z.re-u := by simp [v]
  have hw : v.im = z.im := by simp [v]
  let p := (((z.re-a)*z.im:ℝ):ℂ)*I - v^2/2
  have hr : p.re = -((z.re-u)^2/2)+z.im^2/2 := by
    rw [show p = (((z.re-a)*z.im:ℝ):ℂ)*I - v^2/2 by rfl,
      Complex.sub_re,Complex.mul_I_re,Complex.ofReal_im,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_re,pow_two,Complex.mul_re,hv,hw]
    ring
  have hi : p.im = (u-a)*z.im := by
    rw [show p = (((z.re-a)*z.im:ℝ):ℂ)*I - v^2/2 by rfl,
      Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_im,pow_two,Complex.mul_im,hv,hw]
    ring
  have he : tiltRotation z.re a z.im * complexPhi (z-u) = unitFactor*Complex.exp p := by
    rw [tiltRotation,complexPhi,mul_left_comm,←Complex.exp_add,←sub_eq_add_neg]
  rw [he,Complex.re_ofReal_mul,Complex.exp_re,hr,hi,Real.exp_add,gauss]
  ring

theorem rotated_mass (z : ℂ) (a : ℝ) (m U : ι → ℝ) :
    (tiltRotation z.re a z.im*cDensity m U z).re =
    (∑ j, rWeight m U z.re j * Real.cos ((U j-a)*z.im))*Real.exp (z.im^2/2) := by
  rw [cDensity,Finset.mul_sum,Complex.re_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cWeight,mul_left_comm,Complex.re_ofReal_mul,rotate_gauss,rWeight]
  ring

end Wits.Gaussian.V13.FixedPath
