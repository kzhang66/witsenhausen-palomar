/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.TblMesh_T_M
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 1: the trapezoidal rule with an arbitrary origin for a
function that is analytic and bounded in a strip, against the standard normal density. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
open V13.Discrete V14.MapTable
open Complex (I)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- Standard normal density. -/
def nd (x : ℝ) : ℝ := (√(2*Real.pi))⁻¹*Real.exp (-(x^2/2))
def ndC (z : ℂ) : ℂ := ((√(2*Real.pi))⁻¹:ℝ)*Complex.exp (-(z^2/2))

theorem nd_pos (x : ℝ) : 0 < nd x := by unfold nd;have := Real.pi_pos;positivity
theorem nd_pdf : nd = gaussianPDFReal 0 1 := by
  funext x
  unfold nd gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  congr 2
  ring
theorem nd_cont : Continuous nd := by unfold nd;fun_prop

theorem ndC_norm (x t : ℝ) : ‖ndC (x+t*I)‖ = Real.exp (t^2/2)*nd x := by
  have hp : 0 ≤ (√(2*Real.pi))⁻¹ := by positivity
  unfold ndC nd
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp,Complex.norm_exp]
  have : (-(((x:ℂ)+t*I)^2/2)).re = -(x^2/2)+t^2/2 := by
    have e : -(((x:ℂ)+t*I)^2/2) = ((-(x^2/2)+t^2/2:ℝ):ℂ)+((-(x*t):ℝ):ℂ)*I := by
      push_cast
      linear_combination (-(t:ℂ)^2/2)*Complex.I_sq
    rw [e]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,Complex.I_re,mul_zero,add_zero]
  rw [this,Real.exp_add]
  ring

theorem ndC_real (x : ℝ) : ndC x = (nd x:ℂ) := by unfold ndC nd;push_cast;rfl
theorem ndC_an (z : ℂ) : AnalyticAt ℂ ndC z := by
  have : Differentiable ℂ ndC := by unfold ndC;fun_prop
  exact this.analyticAt z

variable {F : ℂ → ℂ} {f g : ℝ → ℝ} {a h x₀ B D : ℝ}

/-- `f` extends to the strip of half width `a` with the bound `g`. -/
structure Wave (a : ℝ) (F : ℂ → ℂ) (f g : ℝ → ℝ) : Prop where
  an : ∀ x t : ℝ, |t| ≤ a → AnalyticAt ℂ F (x+t*I)
  le : ∀ x t : ℝ, |t| ≤ a → ‖F (x+t*I)‖ ≤ g x
  re : ∀ x : ℝ, F x = (f x:ℂ)

theorem Wave.nonneg (w : Wave a F f g) (ha : 0 ≤ a) (x : ℝ) : 0 ≤ g x :=
  (norm_nonneg _).trans (w.le x 0 (by rwa [abs_zero]))
theorem Wave.abs (w : Wave a F f g) (ha : 0 ≤ a) (x : ℝ) : |f x| ≤ g x := by
  have := w.le x 0 (by rwa [abs_zero])
  rwa [Complex.ofReal_zero,zero_mul,add_zero,w.re,Complex.norm_real] at this
theorem Wave.cont (w : Wave a F f g) (ha : 0 ≤ a) : Continuous f := by
  have h : Continuous (fun x : ℝ => (f x:ℂ)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have k : AnalyticAt ℂ F x := by simpa using w.an x 0 (by rwa [abs_zero])
    have := k.continuousAt.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto
    simpa only [Function.comp_def,w.re] using! this
  simpa using! Complex.continuous_re.comp h

theorem quad_shift (x x₀ : ℝ) : (x+x₀)^2/8-(x+x₀)^2/2 ≤ 3/4*x₀^2-x^2/4 := by
  nlinarith only [sq_nonneg (x+3*x₀)]

theorem wave_int (w : Wave a F f g) (ha : 0 ≤ a) (hc : Continuous g) (hd : ∀ x, g x ≤ D*Real.exp (x^2/8)) :
    Integrable (fun x => g x*nd x) := by
  have d₀ : 0 ≤ D := by
    have := (w.nonneg ha 0).trans (hd 0)
    norm_num at this
    exact this
  have hi : Integrable (fun x : ℝ => D*(√(2*Real.pi))⁻¹*Real.exp (-(3/8)*x^2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine hi.mono' (hc.mul nd_cont).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (w.nonneg ha x) (nd_pos x).le)]
  refine (mul_le_mul_of_nonneg_right (hd x) (nd_pos x).le).trans (le_of_eq ?_)
  unfold nd
  rw [show -(3/8)*x^2 = x^2/8+-(x^2/2) by ring,Real.exp_add]
  ring

/-- The mesh error, with the strip bound. -/
theorem wave_mesh (w : Wave a F f g) (ha : 0 < a) (ha' : a ≤ 1) (hh : 0 < h) (hc : Continuous g)
    (hd : ∀ x, g x ≤ D*Real.exp (x^2/8)) (hB : ∫ x, g x*nd x ≤ B) (B₀ : 0 < B) (x₀ : ℝ) :
    Summable (fun n : ℤ => f (n*h+x₀)*nd (n*h+x₀)) ∧
    |h*(∑' n : ℤ, f (n*h+x₀)*nd (n*h+x₀))-∫ x, f x*nd x| ≤
      2*(Real.exp (a^2/2)*B)/(Real.exp (2*Real.pi*a/h)-1) := by
  have hi := wave_int w ha.le hc hd
  have d₀ : 0 ≤ D := by
    have := (w.nonneg ha.le 0).trans (hd 0)
    norm_num at this
    exact this
  let G : ℂ → ℂ := fun z => F (z+x₀)*ndC (z+x₀)
  have shift (x t : ℝ) : (x:ℂ)+t*I+x₀ = ((x+x₀:ℝ):ℂ)+t*I := by push_cast;ring
  have nt (t : ℝ) (ht : |t| ≤ a) : Real.exp (t^2/2) ≤ Real.exp (a^2/2) :=
    Real.exp_le_exp.mpr (by have := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2;linarith only [this])
  have hn (x t : ℝ) (ht : |t| ≤ a) : ‖G (x+t*I)‖ ≤ Real.exp (a^2/2)*(g (x+x₀)*nd (x+x₀)) := by
    change ‖F ((x:ℂ)+t*I+x₀)*ndC ((x:ℂ)+t*I+x₀)‖ ≤ _
    rw [shift,norm_mul,ndC_norm]
    have h₁ := mul_le_mul (w.le (x+x₀) t ht) (mul_le_mul_of_nonneg_right (nt t ht) (nd_pos (x+x₀)).le)
      (mul_nonneg (Real.exp_pos _).le (nd_pos _).le) (w.nonneg ha.le _)
    exact h₁.trans (le_of_eq (by ring))
  have an (x t : ℝ) (ht : |t| ≤ a) : AnalyticAt ℂ G (x+t*I) := by
    have e : AnalyticAt ℂ (fun z : ℂ => z+x₀) (x+t*I) := by fun_prop
    have h₁ : AnalyticAt ℂ F ((fun z : ℂ => z+x₀) (x+t*I)) := by
      change AnalyticAt ℂ F ((x:ℂ)+t*I+x₀)
      rw [shift]
      exact w.an _ t ht
    exact (AnalyticAt.comp (g:=F) (f:=fun z : ℂ => z+x₀) (x:=(x:ℂ)+t*I) h₁ e).mul
      (AnalyticAt.comp (g:=ndC) (f:=fun z : ℂ => z+x₀) (x:=(x:ℂ)+t*I) (ndC_an _) e)
  have ea : 1/(1/a) = a := one_div_one_div a
  have band : Band G (1/a) (Real.exp (a^2/2)*B) (Real.exp (a^2/2)*(D*(√(2*Real.pi))⁻¹*Real.exp (3/4*x₀^2))+1) := by
    refine ⟨by rw [le_div_iff₀ ha];linarith only [ha'],by positivity,by positivity,?_,?_,?_⟩
    · intro x t ht
      rw [ea] at ht
      exact an x t ht
    · intro x t ht
      rw [ea] at ht
      refine (hn x t ht).trans ?_
      have h₁ : g (x+x₀)*nd (x+x₀) ≤ D*(√(2*Real.pi))⁻¹*Real.exp (3/4*x₀^2)*Real.exp (-(x^2/4)) := by
        refine (mul_le_mul_of_nonneg_right (hd _) (nd_pos _).le).trans ?_
        have h₂ : Real.exp ((x+x₀)^2/8)*Real.exp (-((x+x₀)^2/2)) ≤ Real.exp (3/4*x₀^2)*Real.exp (-(x^2/4)) := by
          rw [←Real.exp_add,←Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [quad_shift x x₀])
        have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ D*(√(2*Real.pi))⁻¹)
        refine le_trans (le_of_eq ?_) (h₃.trans (le_of_eq ?_))
        · unfold nd;ring
        ring
      have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (a^2/2)).le
      have h₃ := Real.exp_pos (-(x^2/4))
      linarith only [h₂,h₃]
    intro t ht
    rw [ea] at ht
    have hs : Integrable (fun x : ℝ => Real.exp (a^2/2)*(g (x+x₀)*nd (x+x₀))) :=
      (hi.comp_add_right x₀).const_mul _
    have hG : Continuous (fun x : ℝ => G (x+t*I)) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      exact (an x t ht).continuousAt.tendsto.comp
        (show ContinuousAt (fun x : ℝ => (x:ℂ)+t*I) x by fun_prop).tendsto
    have h₁ := hs.mono' hG.aestronglyMeasurable (.of_forall fun x => hn x t ht)
    refine ⟨h₁,(integral_mono h₁.norm hs fun x => hn x t ht).trans ?_⟩
    rw [integral_const_mul,integral_add_right_eq_self (fun x => g x*nd x) x₀]
    exact mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
  have hr (x : ℝ) : G x = ((f (x+x₀)*nd (x+x₀):ℝ):ℂ) := by
    change F ((x:ℂ)+x₀)*ndC ((x:ℂ)+x₀) = _
    rw [←Complex.ofReal_add,w.re,ndC_real,Complex.ofReal_mul]
  obtain ⟨k₁,k₂⟩ := free_mesh band (inv_pos.mpr hh) (f:=fun x => f (x+x₀)*nd (x+x₀)) hr
  have e₁ (n : ℤ) : (n:ℝ)/h⁻¹ = n*h := div_inv_eq_mul _ _
  simp only [mesh,e₁,inv_inv] at k₁ k₂
  rw [integral_add_right_eq_self (fun x => f x*nd x) x₀] at k₂
  refine ⟨k₁,k₂.trans (le_of_eq ?_)⟩
  unfold leak
  have : 2*Real.pi*h⁻¹/(1/a) = 2*Real.pi*a/h := by field_simp
  rw [this]

/-! ### Closure -/
variable {F₁ F₂ : ℂ → ℂ} {f₁ f₂ g₁ g₂ : ℝ → ℝ}
theorem Wave.add (u : Wave a F₁ f₁ g₁) (v : Wave a F₂ f₂ g₂) :
    Wave a (fun z => F₁ z+F₂ z) (fun x => f₁ x+f₂ x) (fun x => g₁ x+g₂ x) :=
  ⟨fun x t h => (u.an x t h).add (v.an x t h),
   fun x t h => (norm_add_le _ _).trans (add_le_add (u.le x t h) (v.le x t h)),
   fun x => by simp only [u.re,v.re,Complex.ofReal_add]⟩
theorem Wave.sub (u : Wave a F₁ f₁ g₁) (v : Wave a F₂ f₂ g₂) :
    Wave a (fun z => F₁ z-F₂ z) (fun x => f₁ x-f₂ x) (fun x => g₁ x+g₂ x) :=
  ⟨fun x t h => (u.an x t h).sub (v.an x t h),
   fun x t h => (norm_sub_le _ _).trans (add_le_add (u.le x t h) (v.le x t h)),
   fun x => by simp only [u.re,v.re,Complex.ofReal_sub]⟩
theorem Wave.mul (u : Wave a F₁ f₁ g₁) (v : Wave a F₂ f₂ g₂) (ha : 0 ≤ a) :
    Wave a (fun z => F₁ z*F₂ z) (fun x => f₁ x*f₂ x) (fun x => g₁ x*g₂ x) :=
  ⟨fun x t h => (u.an x t h).mul (v.an x t h),
   fun x t h => by
    rw [norm_mul]
    exact mul_le_mul (u.le x t h) (v.le x t h) (norm_nonneg _) (u.nonneg ha x),
   fun x => by simp only [u.re,v.re,Complex.ofReal_mul]⟩
theorem Wave.const (a c : ℝ) : Wave a (fun _ => (c:ℂ)) (fun _ => c) (fun _ => |c|) :=
  ⟨fun _ _ _ => analyticAt_const,fun _ _ _ => by rw [Complex.norm_real];rfl,fun _ => rfl⟩
theorem Wave.expo (a c : ℝ) : Wave a (fun z => Complex.exp (c*z)) (fun x => Real.exp (c*x)) (fun x => Real.exp (c*x)) := by
  refine ⟨fun x t _ => ?_,fun x t _ => ?_,fun x => ?_⟩
  · have : Differentiable ℂ (fun z : ℂ => Complex.exp (c*z)) := by fun_prop
    exact this.analyticAt _
  · rw [Complex.norm_exp]
    refine le_of_eq ?_
    congr 1
    simp
  push_cast
  rfl
theorem Wave.lin (a : ℝ) : Wave a (fun z => z) (fun x => x) (fun x => |x|+a) := by
  refine ⟨fun x t _ => analyticAt_id,fun x t h => ?_,fun x => rfl⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
  exact add_le_add le_rfl h
theorem Wave.mono (u : Wave a F₁ f₁ g₁) (h : ∀ x, g₁ x ≤ g₂ x) : Wave a F₁ f₁ g₂ :=
  ⟨u.an,fun x t k => (u.le x t k).trans (h x),u.re⟩

/-! ### The logistic function in a strip -/
/-- `1/(1+e^{-t})`. -/
def sig (t : ℝ) : ℝ := (1+Real.exp (-t))⁻¹
theorem sig_pos (t : ℝ) : 0 < sig t := inv_pos.mpr (by positivity)
theorem sig_lt (t : ℝ) : sig t < 1 := inv_lt_one_of_one_lt₀ (by have := Real.exp_pos (-t);linarith only [this])
theorem sig_neg (t : ℝ) : sig (-t) = 1-sig t := by
  unfold sig
  have h := Real.exp_pos t
  rw [neg_neg,Real.exp_neg]
  field_simp
  (try ring)

/-- For an angle up to `5*π/6` the modulus of `1+e^{-z}` is at least `1/2`. -/
theorem den_low {s w : ℝ} (h : |w| ≤ 5*Real.pi/6) : 1/4 ≤ Complex.normSq (1+Complex.exp (((-s:ℝ):ℂ)+((-w:ℝ):ℂ)*I)) := by
  have hc : -(√3/2) ≤ Real.cos w := by
    have h₁ : Real.cos (5*Real.pi/6) = -(√3/2) := by
      rw [show 5*Real.pi/6 = Real.pi-Real.pi/6 by ring,Real.cos_pi_sub,Real.cos_pi_div_six]
    rw [←h₁,←Real.cos_abs w]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [Real.pi_pos]) h
  have hp := Real.exp_pos (-s)
  have e : (1:ℂ)+Complex.exp (((-s:ℝ):ℂ)+((-w:ℝ):ℂ)*I) =
      ((1+Real.exp (-s)*Real.cos w:ℝ):ℂ)+((-(Real.exp (-s)*Real.sin w):ℝ):ℂ)*I := by
    rw [Complex.exp_add,←Complex.ofReal_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
      Real.cos_neg,Real.sin_neg]
    push_cast
    ring
  rw [e,Complex.normSq_add_mul_I]
  have hs := Real.sin_sq_add_cos_sq w
  have : (1+Real.exp (-s)*Real.cos w)^2+(-(Real.exp (-s)*Real.sin w))^2 =
      1+2*Real.exp (-s)*Real.cos w+Real.exp (-s)^2 := by linear_combination (Real.exp (-s))^2*hs
  rw [this]
  have h3 : √3^2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith only [sq_nonneg (Real.exp (-s)-√3/2),mul_le_mul_of_nonneg_left hc hp.le,h3]

/-- The share along the line `b+y*x`. -/
theorem Wave.sigm {y : ℝ} (b : ℝ) (h : a*|y| ≤ 5*Real.pi/6) :
    Wave a (fun z => (1+Complex.exp (-(b+y*z)))⁻¹) (fun x => sig (b+y*x)) (fun _ => 2) := by
  have e (x t : ℝ) : -((b:ℂ)+y*(x+t*I)) = ((-(b+y*x):ℝ):ℂ)+((-(y*t):ℝ):ℂ)*I := by push_cast;ring
  have k (x t : ℝ) (ht : |t| ≤ a) := den_low (s:=b+y*x) (w:=y*t) (by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg y),h])
  refine ⟨fun x t ht => ?_,fun x t ht => ?_,fun x => ?_⟩
  · have k := k x t ht
    have n : (1:ℂ)+Complex.exp (-(b+y*(x+t*I))) ≠ 0 := by
      rw [e]
      intro h₀
      rw [h₀,Complex.normSq_zero] at k
      norm_num at k
    have d : Differentiable ℂ (fun z : ℂ => 1+Complex.exp (-(b+y*z))) := by fun_prop
    exact (d.analyticAt _).inv n
  · have k := k x t ht
    change ‖((1:ℂ)+Complex.exp (-(b+y*(x+t*I))))⁻¹‖ ≤ _
    rw [e,norm_inv]
    have : 1/2 ≤ ‖(1:ℂ)+Complex.exp (((-(b+y*x):ℝ):ℂ)+((-(y*t):ℝ):ℂ)*I)‖ := by
      rw [Complex.norm_def]
      apply Real.le_sqrt_of_sq_le
      norm_num
      norm_num at k
      linarith only [k]
    calc _ ≤ (1/2:ℝ)⁻¹ := inv_anti₀ (by positivity) this
      _ = _ := by norm_num
  unfold sig
  push_cast
  rfl

end Wits.Gaussian.V14.R17
end
