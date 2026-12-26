/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

def Center (f : ℝ → ℝ) (a : ℝ) := f a < 0.35 ∧ deriv f a=0
def low (f : ℝ → ℝ) := {z | f z < 0.35}
def basin (f : ℝ → ℝ) (a : ℝ) := connectedComponentIn (low f) a

theorem Forced.ray (hf : Forced f) (a : ℝ) (he : e^2=1) (hd : 0 ≤ d) (hu : d ≤ reach) :
    freq*(f a-0.35)*cos (freq*d)+e*deriv f a*sin (freq*d) ≤ freq*(f (a+e*d)-0.35) ∧
    e*deriv f a*cos (freq*d)-freq*(f a-0.35)*sin (freq*d) ≤ e*deriv f (a+e*d) := by
  have hh := (hf.turn a he).compare hd hu
  simp only [path_deriv hf.diff] at hh
  simpa only [path,mul_zero,add_zero] using hh

theorem Forced.cosine (hf : Forced f) (ha : deriv f a=0) (he : e^2=1)
    (hd : 0 ≤ d) (hu : d ≤ reach) :
    0.35-(0.35-f a)*cos (freq*d) ≤ f (a+e*d) ∧
    freq*(0.35-f a)*sin (freq*d) ≤ e*deriv f (a+e*d) := by
  have hh := hf.ray a he hd hu
  rw [ha] at hh
  constructor
  · apply le_of_mul_le_mul_left _ freq_pos
    linarith only [hh.1]
  linarith only [hh.2]

theorem cos_quadratic (hd : 0 ≤ d) (hu : d ≤ reach) :
    cos (freq*d) ≤ 1-(d/0.972)^2 := by
  have hp := reach_pos
  have hpi : 0 < π/4 := by positivity
  have hs : ConcaveOn ℝ (Icc 0 (π/4)) sin := by
    apply concaveOn_of_deriv2_nonpos' (convex_Icc _ _) Real.differentiable_sin.differentiableOn
      (by rw [Real.deriv_sin];exact Real.differentiable_cos.differentiableOn)
    intro y h
    change deriv (deriv sin) y ≤ 0
    rw [Real.deriv_sin,Real.deriv_cos]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2]))
  have h1 : 0 ≤ d/reach := by positivity
  have h2 : d/reach ≤ 1 := (div_le_one hp).mpr hu
  have hh := hs.2 (left_mem_Icc.mpr hpi.le) (right_mem_Icc.mpr hpi.le)
    (sub_nonneg.mpr h2) h1 (sub_add_cancel 1 (d/reach))
  simp only [smul_eq_mul,mul_zero,zero_add,Real.sin_zero,Real.sin_pi_div_four] at hh
  have he : d/reach*(π/4) = freq*d/2 := by
    rw [div_mul_eq_mul_div,div_eq_iff hp.ne']
    linarith only [congrArg (fun q : ℝ => q*d) reach_eq]
  rw [he] at hh
  have hl : d/0.972*(sqrt 2/2) ≤ sin (freq*d/2) :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd hp reach_bounds.2.le)
      (by positivity)).trans hh
  have hq := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow,div_pow (sqrt 2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hq
  have hg := Real.cos_two_mul (freq*d/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hg
  linarith only [Real.sin_sq_add_cos_sq (freq*d/2),hg,hq]

theorem Forced.coarse (hf : Forced f) (ha : Center f a) (he : e^2=1)
    (hd : 0 ≤ d) (hu : d ≤ reach) :
    f a+(0.35-f a)*(d/0.972)^2 ≤ f (a+e*d) := by
  linarith only [(hf.cosine ha.2 he hd hu).1,
    mul_le_mul_of_nonneg_left (cos_quadratic hd hu) (sub_nonneg.mpr ha.1.le)]

end Wits.Gaussian.Local.Low
