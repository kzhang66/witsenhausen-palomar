/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoPairExp

@[expose] public section

/-! ### V14AdjacentTilt -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def tiltI (ℓ r θ : ℝ) := ∫ x in ℓ..r, exp (θ*x)
def tiltM (ℓ r θ : ℝ) := ∫ x in ℓ..r, x*exp (θ*x)
def tiltS (ℓ r θ : ℝ) := ∫ x in ℓ..r, x^2*exp (θ*x)
def tiltMean (ℓ r θ : ℝ) := tiltM ℓ r θ/tiltI ℓ r θ

theorem tilt_pos (hab : ℓ < r) (θ : ℝ) : 0 < tiltI ℓ r θ := by
  apply intervalIntegral.integral_pos hab (by fun_prop)
    (fun _ _ => (Real.exp_pos _).le)
  exact ⟨ℓ,left_mem_Icc.mpr hab.le,Real.exp_pos _⟩

theorem tilt_cont (hab : ℓ < r) : Continuous (tiltMean ℓ r) := by
  have hI : Continuous (tiltI ℓ r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun t x => exp (t*x)) (by unfold Function.uncurry; fun_prop) ℓ r
  have hM : Continuous (tiltM ℓ r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun t x => x*exp (t*x)) (by unfold Function.uncurry; fun_prop) ℓ r
  exact hM.div hI (fun θ => (tilt_pos hab θ).ne')

theorem tilt_relations (ℓ r θ : ℝ) :
    θ*tiltI ℓ r θ = exp (θ*r)-exp (θ*ℓ) ∧
    tiltI ℓ r θ+θ*tiltM ℓ r θ = r*exp (θ*r)-ℓ*exp (θ*ℓ) ∧
    2*tiltM ℓ r θ+θ*tiltS ℓ r θ = r^2*exp (θ*r)-ℓ^2*exp (θ*ℓ) := by
  have hE (x : ℝ) : HasDerivAt (fun t => exp (θ*t)) (θ*exp (θ*x)) x := by
    convert ((hasDerivAt_id' x).const_mul θ).exp using 1
    ring
  have hE1 (x : ℝ) : HasDerivAt (fun t => t*exp (θ*t)) (exp (θ*x)+θ*(x*exp (θ*x))) x := by
    convert (hasDerivAt_id' x).fun_mul (hE x) using 1
    ring
  have hE2 (x : ℝ) : HasDerivAt (fun t => t^2*exp (θ*t))
      (2*(x*exp (θ*x))+θ*(x^2*exp (θ*x))) x := by
    convert ((hasDerivAt_id' x).fun_pow 2).fun_mul (hE x) using 1
    ring
  have hI : Continuous (fun x => exp (θ*x)) := by fun_prop
  have hM : Continuous (fun x => x*exp (θ*x)) := by fun_prop
  have hS : Continuous (fun x => x^2*exp (θ*x)) := by fun_prop
  unfold tiltI tiltM tiltS
  refine ⟨?_,?_,?_⟩
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hE x)
      ((continuous_const.fun_mul hI).intervalIntegrable _ _)
  · rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (hI.intervalIntegrable _ _) ((continuous_const.fun_mul hM).intervalIntegrable _ _)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hE1 x)
      ((hI.fun_add (continuous_const.fun_mul hM)).intervalIntegrable _ _)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((continuous_const.fun_mul hM).intervalIntegrable _ _)
        ((continuous_const.fun_mul hS).intervalIntegrable _ _)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hE2 x)
    (((continuous_const.fun_mul hM).fun_add (continuous_const.fun_mul hS)).intervalIntegrable _ _)

theorem tilt_flatten (ℓ r θ m : ℝ) :
    θ^2*(tiltM ℓ r θ-m*tiltI ℓ r θ) =
      (θ*(r-m)-1)*exp (θ*r)+(θ*(m-ℓ)+1)*exp (θ*ℓ) := by
  obtain ⟨h1,h2,_⟩ := tilt_relations ℓ r θ
  linarith only [congrArg (fun x => θ*x) h2,congrArg (fun x => θ*m*x) h1,h1]

theorem tilt_exists (hm : m ∈ Ioo ℓ r) : ∃ θ, tiltMean ℓ r θ = m := by
  have hl := sub_pos.mpr hm.1
  have hr := sub_pos.mpr hm.2
  let t := -(m-ℓ)⁻¹
  let s := (r-m)⁻¹
  have ht : t < 0 := neg_lt_zero.mpr (inv_pos.mpr hl)
  have hs : 0 < s := inv_pos.mpr hr
  have hL : tiltMean ℓ r t ≤ m := by
    rw [tiltMean,div_le_iff₀ (tilt_pos (hm.1.trans hm.2) _),← sub_nonpos]
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero ht.ne)
    rw [tilt_flatten,show t*(m-ℓ)+1=0 by unfold t;grind,zero_mul,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      ht.le hr.le).trans (by norm_num))) (Real.exp_pos _).le
  have hR : m ≤ tiltMean ℓ r s := by
    rw [tiltMean,le_div_iff₀ (tilt_pos (hm.1.trans hm.2) _),← sub_nonneg]
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hs.ne')
    rw [tilt_flatten,show s*(r-m)-1=0 by unfold s;grind,zero_mul,zero_add]
    positivity
  obtain ⟨θ,_,hθ⟩ := intermediate_value_Icc (ht.trans hs).le (tilt_cont (hm.1.trans hm.2)).continuousOn
    ⟨hL,hR⟩
  exact ⟨θ,hθ⟩
end Wits.Gaussian.V14.Adjacent
end
end

/-! ### V14GeoPairMeet -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Packet

def meet (d t z : ℝ) := harm (φ 0 z) (t*φ d z)

theorem meet_pos (ht : 0 < t) (d z : ℝ) : 0 < meet d t z := by
  have h0 := phi_pos 0 z
  have h1 := phi_pos d z
  unfold meet harm
  positivity

theorem meet_div (ht : 0 < t) (d z : ℝ) :
    meet d t z = 1/((φ 0 z)⁻¹+(t*φ d z)⁻¹) := by
  have h0 := phi_pos 0 z
  have h1 := phi_pos d z
  unfold meet harm
  field_simp
  ring

theorem phi_recip (d z u : ℝ) :
    (φ d (z+u))⁻¹ = (φ d z)⁻¹ * Real.exp ((z-d)*u+u^2/2) := by
  rw [← div_eq_inv_mul,eq_div_iff (phi_pos _ _).ne',inv_mul_eq_iff_eq_mul₀ (phi_pos _ _).ne']
  rw [eq_comm,mul_comm _ (Real.exp _)]
  unfold φ
  rw [normalize,normalize,W,W,mul_left_comm,← Real.exp_add]
  congr 2
  ring

def pairDen (d t z u : ℝ) := (φ 0 z)⁻¹ * Real.exp (d*u/2) +
  (t*φ d z)⁻¹ * Real.exp (-(d*u/2))

theorem pairDen_pos (ht : 0 < t) (d z u : ℝ) : 0 < pairDen d t z u := by
  have h0 := phi_pos 0 z
  have h1 := phi_pos d z
  unfold pairDen
  positivity

theorem meet_shift (ht : 0 < t) (d z u : ℝ) :
    meet d t (z+u) = Real.exp (-(u^2/2)) *
      (Real.exp (-((z-d/2)*u))/pairDen d t z u) := by
  have hd : (φ 0 (z+u))⁻¹+(t*φ d (z+u))⁻¹ =
      Real.exp (u^2/2)*Real.exp ((z-d/2)*u)*pairDen d t z u := by
    rw [pairDen,mul_inv,phi_recip,phi_recip,mul_inv,mul_add,← mul_assoc t⁻¹]
    congr 1
    · rw [← Real.exp_add,mul_left_comm,← Real.exp_add]
      congr 2
      ring
    rw [← Real.exp_add,mul_left_comm,← Real.exp_add]
    congr 2
    ring
  rw [meet_div ht,hd,Real.exp_neg,Real.exp_neg,one_div,mul_inv,mul_inv]
  ring

theorem den_sum (ht : 0 < t) (d z u : ℝ) :
    pairDen d t z u+pairDen d t z (-u) ≤
      ((φ 0 z)⁻¹+(t*φ d z)⁻¹)*(2*Real.exp ((d*u/2)^2/2)) := by
  have h0 := phi_pos 0 z
  have h1 := phi_pos d z
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (paired_exps _) (by positivity))
  unfold pairDen
  rw [mul_neg,neg_div,neg_neg]
  ring

theorem paired_meet (ht : 0 < t) (d z u : ℝ) :
    2*meet d t z*(1-(1+d^2/4)*u^2/2) ≤ meet d t (z+u)+meet d t (z-u) := by
  have h1 := pairDen_pos ht d z u
  have h2 := pairDen_pos ht d z (-u)
  have h3 := paired_div h1 h2 (Real.exp_pos (-((z-d/2)*u)))
  have h4 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (add_pos h1 h2) (den_sum ht d z u)
  have h5 : 1-(1+d^2/4)*u^2/2 ≤ Real.exp (-(u^2/2)-((d*u/2)^2/2)) :=
    le_trans (le_of_eq (by ring)) (Real.add_one_le_exp _)
  rw [sub_eq_add_neg z u,meet_shift ht,meet_shift ht _ _ (-u),neg_sq,mul_neg,neg_neg,← mul_add]
  rw [← Real.exp_neg (-( (z-d/2)*u)),neg_neg] at h3
  refine le_trans (mul_le_mul_of_nonneg_left h5 (mul_nonneg (by norm_num) (meet_pos ht d z).le))
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h4.trans h3) (Real.exp_pos _).le))
  rw [meet_div ht,Real.exp_sub]
  have h0 := phi_pos 0 z
  have h1' := phi_pos d z
  field_simp
  ring

end Wits.Gaussian.V14.Geo
end
end
