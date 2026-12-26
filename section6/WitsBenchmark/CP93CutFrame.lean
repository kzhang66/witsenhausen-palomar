/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP91CutFilter

@[expose] public section

-- frames of the cuts
-- V14AdjacentExtended.lean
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

open Outer Outer.Debit.Source

theorem dens_symmetric (hp : p.σ=5) (x : ℝ) : dens p (-x)=dens p x := by
  rw [Geo.dens_exp hp,Geo.dens_exp hp,neg_sq]

theorem mean_center (hp : p.σ=5) (h : a < b) (hc : 0 ≤ a+b) :
    0 ≤ meanX p a b ∧ meanX p a b ≤ (a+b)/2 := by
  have hm := mean_moves hp (neg_lt_neg h) h (by linarith) (by linarith)
  rw [reverse_id hp h] at hm
  refine ⟨?_,by linarith only [hm]⟩
  rw [mean_formula hp h,← Geo.span p h.le]
  apply div_nonneg _ (interval_mass_pos p h).le
  apply mul_nonneg (by norm_num)
  rw [sub_nonneg,Geo.dens_exp hp,Geo.dens_exp hp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) hc])) (div_nonneg norm_pos.le (by norm_num))

theorem second_extended (hp : p.σ = 5) (hab : a < b) (hm : 0 < a+2*Outer.Debit.Source.mean p a b) :
    moment p a b ≤ 2*(Outer.Debit.Source.mean p a b)^2 := by
  let s := 2*Outer.Debit.Source.mean p a b
  have hi := excess_integrable p a b
  have hq := sample p a b
  have hn := normalized p hab
  apply le_of_mul_le_mul_right _ (pos p hab)
  by_cases hs : s ≤ b-a
  · have he := centered hp hab.le hs
    have h₀ : Integrable (fun x => (x-a)^2-s*(x-a)) (p.source.restrict (Ioc a b)) :=
      hq.sub (hi.const_mul s)
    have h₁ : Integrable (fun x => 50*(x-a)-25*s) (p.source.restrict (Ioc a b)) :=
      (hi.const_mul 50).sub (integrable_const _)
    rw [integral_sub (h₀.const_mul (a+s)) h₁,integral_const_mul,
      integral_sub hq (hi.const_mul s),integral_sub (hi.const_mul 50) (integrable_const _),
      integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul,hn.1,hn.2] at he
    have hh : 0 < a+s := hm
    apply le_of_mul_le_mul_left _ hh
    unfold s mass at he ⊢
    linarith only [he]
  have hi' : (∫ x in Ioc a b, (x-a)^2 ∂p.source) ≤ ∫ x in Ioc a b, s*(x-a) ∂p.source := by
    apply integral_mono_ae hq (hi.const_mul s)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx.2,not_le.mp hs]) (sub_nonneg.mpr hx.1.le)
  rw [integral_const_mul,hn.1,hn.2] at hi'
  unfold s at hi'
  linarith only [hi']


theorem scatter_left (hp : p.σ=5) (hab : a < b) :
    Outer.Debit.Source.variance p a b ≤ (meanX p a b-a)^2 := by
  by_cases hc : 0 ≤ a+b
  · have hm := mean_center hp hab hc
    have hi := mean_inside hp hab
    rw [mean_eq p hab] at hm hi ⊢
    rw [Outer.Debit.Source.variance_formula p hab]
    linarith only [second_extended hp hab (by linarith only [hm.1,hi.1])]
  have hm := mean_center hp (neg_lt_neg hab) (by linarith)
  rw [reverse_id hp hab] at hm
  rw [scatter_density hp hab]
  refine (normal_variance hp hab).trans ?_
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ (b-a)/2)
    (by linarith only [hm.2] : (b-a)/2 ≤ meanX p a b-a) 2
  linarith only [hh,sq_nonneg (b-a)]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentSkew.lean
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

open Outer Outer.Debit

def third (p : Parameters) (a b : ℝ) :=
  (∫ x in a..b, (x-meanX p a b)^3*dens p x)

theorem balanced (h : a < b) (p : Parameters) :
    (∫ x in a..b, (x-meanX p a b)*dens p x) = 0 := by
  rw [← integrate_density p _ h.le,mean_eq p h]
  simp_rw [← sub_sub]
  exact source_center p h

theorem centred_sq (h : a < b) (p : Parameters) :
    (∫ x in a..b, (x-meanX p a b)^2*dens p x) = Source.variance p a b*Source.mass p a b := by
  rw [← integrate_density p _ h.le,Source.variance,div_mul_cancel₀ _ (Source.pos p h).ne',mean_eq p h]
  simp_rw [← sub_sub]

theorem skew_bound (hp : p.σ=5) (h : a < b) :
    |third p a b| ≤ (b-a)*(Source.variance p a b*Source.mass p a b) := by
  have hm := mean_inside hp h
  have hc := continuous_dens hp
  rw [← centred_sq h,third,← intervalIntegral.integral_const_mul]
  have hi : IntervalIntegrable (fun x => (x-meanX p a b)^3*dens p x) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hj : IntervalIntegrable (fun x => (b-a)*((x-meanX p a b)^2*dens p x)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hh (x : ℝ) : 0 ≤ (x-meanX p a b)^2*dens p x :=
    mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..)
  rw [abs_le,← intervalIntegral.integral_neg]
  constructor
  · apply intervalIntegral.integral_mono_on h.le hj.neg hi
    intro x hx
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right (show -(b-a) ≤ x-meanX p a b by
      linarith only [hx.1,hm.2]) (hh x)]
  apply intervalIntegral.integral_mono_on h.le hi hj
  intro x hx
  linarith only [mul_le_mul_of_nonneg_right (show x-meanX p a b ≤ b-a by
    linarith only [hx.2,hm.1]) (hh x)]

theorem skew_value (hp : p.σ=5) (h : a < b) :
    third p a b = 25*((a-meanX p a b)^2*dens p a - (b-meanX p a b)^2*dens p b)-
      meanX p a b*(Source.variance p a b*Source.mass p a b) := by
  let m := meanX p a b
  have hc := continuous_dens hp
  have hd (x : ℝ) : HasDerivAt (fun y => -25*((y-m)^2*dens p y))
      ((x-m)^3*dens p x+m*((x-m)^2*dens p x)-50*((x-m)*dens p x)) x := by
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).sub_const m).fun_pow 2).fun_mul (Geo.dens_diff hp x)).const_mul (-25)) (Eq.symm ?_)
    ring
  have h₁ : IntervalIntegrable (fun x => (x-m)^3*dens p x) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₂ : IntervalIntegrable (fun x => m*((x-m)^2*dens p x)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₃ : IntervalIntegrable (fun x => 50*((x-m)*dens p x)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (h₁.add h₂) h₃,intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hh
  unfold m at hh
  rw [balanced h,centred_sq h] at hh
  unfold third
  linarith only [hh]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentSign.lean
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

open Outer Outer.Debit
def cubicDiff (m a x : ℝ) := ((x-m)^3 - (m-a)^2*(x-m))

theorem cubic_reflect (m a x : ℝ) : cubicDiff m a (2*m-x)= -cubicDiff m a x := by
  unfold cubicDiff;ring

theorem cubic_sign (ha : a ≤ m) (hx : m ≤ x) :
    (x ≤ 2*m-a → cubicDiff m a x ≤ 0) ∧ (2*m-a ≤ x → 0 ≤ cubicDiff m a x) := by
  rw [show cubicDiff m a x=(x-m)*(x-a)*(x-(2*m-a)) by unfold cubicDiff;ring]
  have hh := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (ha.trans hx))
  exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr h),
    fun h => mul_nonneg hh (sub_nonneg.mpr h)⟩

theorem cubic_inner (hp : p.σ=5) (ha : a < m) (hm : 0 ≤ m) :
    0 ≤ ∫ x in a..2*m-a, cubicDiff m a x*dens p x := by
  let f := fun x => cubicDiff m a x*dens p x
  have hc := continuous_dens hp
  have hf : Continuous f := by unfold f cubicDiff;fun_prop
  have he := intervalIntegral.integral_comp_sub_left (a:=m) (b:=2*m-a) f (2*m)
  rw [show 2*m-(2*m-a)=a by ring,show 2*m-m=m by ring] at he
  change 0 ≤ ∫ x in a..2*m-a, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a m)
    (hf.intervalIntegrable m (2*m-a)),← he,← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hf.intervalIntegrable _ _)]
  apply intervalIntegral.integral_nonneg (by linarith)
  intro x hx
  have hd : dens p x ≤ dens p (2*m-x) := by
    rw [Geo.dens_exp hp,Geo.dens_exp hp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg norm_pos.le (by norm_num))
    linarith only [mul_nonneg hm (sub_nonneg.mpr hx.1)]
  unfold f
  rw [cubic_reflect]
  linarith only [mul_le_mul_of_nonpos_left hd ((cubic_sign ha.le hx.1).1 hx.2)]

theorem third_sign (hp : p.σ=5) (h : a < b) (hc : 0 ≤ a+b) :
    0 ≤ third p a b := by
  let m := meanX p a b
  have ha : a < m := (mean_inside hp h).1
  have hm : 0 ≤ m ∧ m ≤ (a+b)/2 := mean_center hp h hc
  have hd := continuous_dens hp
  have hf : Continuous (fun x => cubicDiff m a x*dens p x) := by unfold cubicDiff;fun_prop
  have hr : 0 ≤ ∫ x in 2*m-a..b, cubicDiff m a x*dens p x := by
    apply intervalIntegral.integral_nonneg (by linarith [hm.2])
    intro x hx
    exact mul_nonneg ((cubic_sign ha.le (by linarith only [hx.1,ha])).2 hx.1)
      (gaussianPDFReal_nonneg ..)
  have hh := add_nonneg (cubic_inner hp ha hm.1) hr
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)] at hh
  have he (x : ℝ) : cubicDiff m a x*dens p x =
      (x-m)^3*dens p x-(m-a)^2*((x-m)*dens p x) := by unfold cubicDiff;ring
  simp_rw [he] at hh
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul] at hh
  unfold m at hh
  rw [balanced h,mul_zero,sub_zero] at hh
  exact hh
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentDerivatives.lean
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

open Outer Outer.Debit
def changeVar (p : Parameters) (a b A B : ℝ) :=
  (B*dens p b*((b-meanX p a b)^2-Source.variance p a b)-
   A*dens p a*((a-meanX p a b)^2-Source.variance p a b))/Source.mass p a b

theorem deriv_moments (hp : p.σ=5) (hf : HasDerivAt f A t) (hg : HasDerivAt g B t) :
    HasDerivAt (fun x => Geo.tail p (f x)-Geo.tail p (g x))
      (B*dens p (g t)-A*dens p (f t)) t ∧
    HasDerivAt (fun x => 25*(dens p (f x)-dens p (g x)))
      (B*dens p (g t)*g t - A*dens p (f t)*f t) t ∧
    HasDerivAt (fun x => 25*(Geo.tail p (f x)-Geo.tail p (g x))+
      25*(f x*dens p (f x)-g x*dens p (g x)))
      (B*dens p (g t)*(g t)^2 - A*dens p (f t)*(f t)^2) t := by
  have h₀ := ((Geo.tail_diff hp _).comp t hf).sub ((Geo.tail_diff hp _).comp t hg)
  have h₁ := (Geo.dens_diff hp _).comp t hf
  have h₂ := (Geo.dens_diff hp _).comp t hg
  refine ⟨?_,?_,?_⟩
  · convert h₀ using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    ring
  · convert (h₁.sub h₂).const_mul 25 using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    ring
  convert (h₀.const_mul 25).add (((hf.mul h₁).sub (hg.mul h₂)).const_mul 25) using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  try simp only [Function.comp_apply]
  ring

theorem deriv_variance (hp : p.σ=5) (hf : HasDerivAt f A t) (hg : HasDerivAt g B t)
    (h : f t < g t) :
    HasDerivAt (fun x => Source.variance p (f x) (g x)) (changeVar p (f t) (g t) A B) t := by
  obtain ⟨h₀,h₁,h₂⟩ := deriv_moments hp hf hg
  have hn : Geo.tail p (f t)-Geo.tail p (g t) ≠ 0 := by
    rw [← Geo.span p h.le]
    exact (interval_mass_pos p h).ne'
  have hd := (h₂.div h₀ hn).sub ((h₁.div h₀ hn).pow 2)
  have hx := hf.continuousAt.eventually_lt hg.continuousAt h
  refine (HasDerivAt.congr_of_eventuallyEq (f:=fun x =>
    (25*(Geo.tail p (f x)-Geo.tail p (g x))+25*(f x*dens p (f x)-g x*dens p (g x)))/
    (Geo.tail p (f x)-Geo.tail p (g x))-(25*(dens p (f x)-dens p (g x))/
    (Geo.tail p (f x)-Geo.tail p (g x)))^2) ?_ ?_)
  · refine HasDerivAt.congr_deriv hd ?_
    simp only [Pi.div_apply,Nat.cast_ofNat,Nat.add_one_sub_one,pow_one]
    rw [changeVar,variance_formula hp h,mean_formula hp h,Source.mass,Geo.span p h.le]
    field_simp
    ring
  filter_upwards [hx] with x hxy
  rw [variance_formula hp hxy,mean_formula hp hxy,add_div,
    mul_div_cancel_right₀ _ (by rw [← Geo.span p hxy.le];exact (interval_mass_pos p hxy).ne')]

theorem left_derivative (hp : p.σ=5) (h : a < b) :
    HasDerivAt (fun u => Source.variance p u b)
      (-(dens p a*((a-meanX p a b)^2-Source.variance p a b))/Source.mass p a b) a := by
  have he := deriv_variance hp (hasDerivAt_id' a) (hasDerivAt_const a b) h
  simpa only [changeVar,zero_mul,zero_sub,one_mul] using he

theorem longer (hp : p.σ=5) (b : ℝ) : AntitoneOn (fun u => Source.variance p u b) (Iio b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Iio _)
  · exact fun x hx => (left_derivative hp hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (left_derivative hp ((show x ∈ Iio b from interior_subset hx))).differentiableAt.differentiableWithinAt
  intro x hx
  have h : x < b := (show x ∈ Iio b from interior_subset hx)
  rw [(left_derivative hp h).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (Source.pos p h).le
  apply neg_nonpos.mpr
  apply mul_nonneg (gaussianPDFReal_nonneg ..)
  have hv := scatter_left hp h
  linarith only [hv]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentTranslation.lean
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

open Outer Outer.Debit

theorem change_eq (hp : p.σ=5) (h : a < b) : changeVar p a b 1 1 =
    -third p a b/(25*Source.mass p a b) := by
  have hm := mean_formula hp h
  rw [← Geo.span p h.le,eq_div_iff (interval_mass_pos p h).ne'] at hm
  rw [changeVar,skew_value hp h]
  have hn := Source.pos p h
  field_simp
  unfold Source.mass
  grind

def trVar (p : Parameters) (L c : ℝ) := Source.variance p (c-L/2) (c+L/2)

theorem translation_deriv (hp : p.σ=5) (hl : 0 < L) (c : ℝ) :
    HasDerivAt (trVar p L)
      (-third p (c-L/2) (c+L/2)/(25*Source.mass p (c-L/2) (c+L/2))) c := by
  have he := deriv_variance hp ((hasDerivAt_id' c).sub_const (L/2))
    ((hasDerivAt_id' c).add_const (L/2)) (by linarith)
  rw [change_eq hp (by linarith)] at he
  exact he

theorem translation_lip (hp : p.σ=5) (hl : 0 < L) (c : ℝ) : |deriv (trVar p L) c| ≤ L^3/300 := by
  have h : c-L/2 < c+L/2 := by linarith
  have hv := normal_variance hp h
  rw [← scatter_density hp h] at hv
  have hm := Source.pos p h
  rw [(translation_deriv hp hl c).deriv,abs_div,abs_neg,abs_of_pos (mul_pos (by norm_num) hm),
    div_le_iff₀ (mul_pos (by norm_num) hm)]
  refine (skew_bound hp h).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hv (mul_pos hl hm).le]

theorem translate_down (hp : p.σ=5) (hl : 0 < L) : AntitoneOn (trVar p L) (Ici 0) := by
  have hd : Differentiable ℝ (trVar p L) := fun _ => (translation_deriv hp hl _).differentiableAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
  intro x hx
  have hx' : x ∈ Ici (0:ℝ) := interior_subset hx
  have h : x-L/2 < x+L/2 := by linarith
  rw [(translation_deriv hp hl x).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (third_sign hp h (by linarith only [show 0 ≤ x from hx'])))
    (mul_nonneg (by norm_num) (Source.pos p h).le)

theorem mirror_variance (hp : p.σ=5) (h : a < b) :
    Source.variance p (-b) (-a)=Source.variance p a b := by
  have hm := reverse_int hp h (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hm
  rw [variance_formula hp (neg_lt_neg h),variance_formula hp h,reverse_id hp h,neg_sq,
    ← Geo.span p (neg_le_neg h.le),← Geo.span p h.le,hm,dens_symmetric hp,dens_symmetric hp]
  ring

theorem translate_order (hp : p.σ=5) (hl : 0 < L) (hc : |c| ≤ |d|) :
    trVar p L d ≤ trVar p L c := by
  have he (x : ℝ) : trVar p L |x|=trVar p L x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,trVar,trVar,show -x-L/2= -(x+L/2) by ring,
      show -x+L/2= -(x-L/2) by ring,mirror_variance hp (by linarith)]
  rw [← he d,← he c]
  exact translate_down hp hl (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) hc
end Wits.Gaussian.V14.Adjacent

end
end
-- V14RankPriceSpan.lean
section
/-! Scalar bounds for the tails, valid on a whole gap and source box. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 12700000
set_option Elab.async false
set_option autoImplicit false
variable {x y p q g G H d D b B j J : ℝ}

theorem price_bell (x : ℝ) : 0 ≤ bell x := by
  simpa only [translated_bell,sub_zero] using gaussianPDFReal_nonneg 0 1 x

theorem bell_transport (x y : ℝ) :
    bell x = Real.exp ((y^2-x^2)/2)*bell y := by
  rw [bell_eq,bell_eq,Quad.shape,Quad.shape,mul_left_comm (Real.exp _),←Real.exp_add]
  ring_nf

theorem short_arc_decreasing (hx : 1 ≤ x) (hxy : x ≤ y) :
    (y+2/y)*bell y ≤ (x+2/x)*bell x := by
  have h₀ : 0 < x := by linarith only [hx]
  have h₁ : 1 ≤ x+2/x := by linarith only [hx,show 0 ≤ 2/x by positivity]
  have h₂ : 2/y ≤ 2/x := div_le_div_of_nonneg_left (by norm_num) h₀ hxy
  have h₃ : y-x+1 ≤ Real.exp ((y^2-x^2)/2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ y+x-2 by linarith only [hx,hxy])]
  rw [bell_transport x y,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (price_bell _)
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ x+2/x by positivity)
  linarith only [h₄,h₂,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hxy)]

theorem long_arc_decreasing (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y^2+3)*bell y ≤ (x^2+3)*bell x := by
  rw [bell_transport x y,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (price_bell _)
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((y^2-x^2)/2))
    (show 0 ≤ x^2+3 by positivity)
  have h₂ := pow_le_pow_left₀ hx hxy 2
  linarith only [h₁,mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ x^2+1 by positivity)]

theorem contact_box (hg : 0 ≤ G) (hG : G ≤ H) (hd : 3.2 ≤ d) (hD : d ≤ D)
    (hb : 0 ≤ b) (hj : 0 ≤ j) (hB : b ≤ B) (hJ : j ≤ J) :
    contactLoss G b j D ≤ contactLoss H B J d := by
  have h₀ : 0 < D-0.26 := by linarith only [hd,hD]
  have h₁ := short_arc_decreasing (show 1 ≤ d-0.26 by linarith only [hd]) (sub_le_sub_right hD 0.26)
  have h₂ : (G+1)*(b+j)/0.08 ≤ (H+1)*(B+J)/0.08 := by gcongr <;> linarith only [hg,hG]
  have h₃ : 0 ≤ (G+1)*(b+j)/0.08 := by positivity
  rw [contactLoss,contactLoss,mul_assoc (_/0.08),mul_assoc (_/0.08)]
  exact mul_le_mul h₂ h₁ (mul_nonneg (by positivity) (price_bell _)) (h₃.trans h₂)

theorem charge_box (hg : 4.2 ≤ g) (hG : G ∈ Icc g H)
    (hb : 0 ≤ b) (hj : 0 ≤ j) :
    chargePrice G b j ≤ contactLoss H b j (g-1) := by
  have h₁ := contact_box (show 0 ≤ G by linarith only [hG.1,hg]) hG.2
    (show 3.2 ≤ g-1 by linarith only [hg]) (sub_le_sub_right hG.1 1) hb hj le_rfl le_rfl
  rw [contactLoss,show G-1-0.26=G-1.26 by ring] at h₁
  exact h₁

theorem exterior_box (hd : 8.4 ≤ d) (hD : d ≤ D) (hp : p ≤ q) :
    exteriorLoss p D ≤ exteriorLoss q d := by
  refine le_trans ?_ (exterior_weaker hp d)
  rw [exteriorLoss,exteriorLoss,mul_assoc,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (long_arc_decreasing (by linarith only [hd]) (sub_le_sub_right hD _)) (by norm_num))
    (Geo.tpos _ _).le

def outsideBox (b g H : ℝ) :=
  b*(H+1)*1.451/0.08*capKernel (g-Adjacent.margin g)

theorem outside_box (hb : 0 ≤ b) (hg : 4.2 ≤ g) (hG : G ∈ Icc g H) :
    outsidePrice b G ≤ outsideBox b g H := by
  have hl : 0.5 ≤ g-Adjacent.margin g := by linarith only [margin_one hg,hg]
  have h₁ : Adjacent.margin G ≤ Adjacent.margin g := by
    unfold Adjacent.margin
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num)
      (by linarith only [hg]) (sub_le_sub_right hG.1 1.4))
  have hp : 0 ≤ G := by linarith only [hg,hG.1]
  have hh := hp.trans hG.2
  rw [outsidePrice,mul_assoc (_/0.08),←capKernel,outsideBox]
  have hv : 0 ≤ capKernel (G-Adjacent.margin G) := by
    unfold capKernel
    exact mul_nonneg (price_bell _) (by positivity)
  refine mul_le_mul ?_ (cap_less hl (sub_le_sub hG.1 h₁)) hv (by positivity)
  gcongr
  exact hG.2

theorem separation_le {a c : ℝ} (hg : g ≤ G) (ha : a ≤ c) :
    separation g a ≤ separation G c := by
  unfold separation
  exact max_le_max le_rfl (sub_le_sub
    (add_le_add hg (max_le_max le_rfl (sub_le_sub ha le_rfl))) le_rfl)

theorem jump_le (hp : p ≤ q) (hg : g ≤ G) : baseJump p g ≤ baseJump q G := by
  unfold baseJump
  refine max_le_max ?_ (sub_le_sub hg ?_)
  all_goals split_ifs <;> linarith

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankFrame.lean
section
/-! Corner pressures with separate predecessor and successor distances.
All of the bounds below use closed boxes, including at a source boundary. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 14500000
set_option Elab.async false
set_option autoImplicit false

structure ForceFrame where
  l : ℝ
  h : ℝ
  g : ℝ
  H : ℝ
  L : ℝ
  U : ℝ
  R : ℝ
  S : ℝ
  K : ℝ
  leftGap : ℝ
  rightGap : ℝ
  b : ℝ
  B : ℝ
  j : ℝ
  J : ℝ

def ForceFrame.valid (s : ForceFrame) :=
  4.2 ≤ s.g ∧ 0 ≤ s.L ∧ 0 ≤ s.R ∧ 0 < s.b ∧ 0 < s.j ∧ s.B ≤ 7*10^6 ∧ s.J ≤ 1 ∧
  s.b ≤ priorRatio (s.l-s.L) s.l ∧ blockPrior s.l s.h s.g s.H s.U ≤ s.B ∧
  s.j ≤ 1-ratioQ s.l (s.l+s.R) ∧ 1-ratioQ s.h (s.h+s.S) ≤ s.J

def ForceFrame.hit (s : ForceFrame) (m a p q G u v : ℝ) :=
  p ∈ Icc s.l s.h ∧ G ∈ Icc s.g s.H ∧
  p-a ∈ Icc s.L s.U ∧ q-p ∈ Icc s.R s.S ∧ a-m ≤ s.K ∧
  s.leftGap ≤ u ∧ s.rightGap ≤ v

def ForceFrame.external (s : ForceFrame) :=
  let D := separation s.g s.leftGap
  let E := separation s.g s.rightGap
  omittedMass (priorRatio (s.h-s.L-s.K) (s.h-s.L)*(1+s.B)) D +
  omittedMass (1/Q₀ s.h) (D+4.2) +
  omittedMass (s.B*ratioQ s.l (s.l+s.R)) E

def ForceFrame.added (s : ForceFrame) :=
  contactLoss s.H s.B s.J (s.g-1) + s.external + 10^(-11:ℤ)

def ForceFrame.deducted (s : ForceFrame) :=
  let D := min (separation s.g s.leftGap) (separation s.g s.rightGap)
  contactLoss s.H s.B s.J (baseJump s.l s.g) +
  exteriorLoss s.h D + outsideBox s.j s.g s.H + outsideBox s.b s.g s.H + 10^(-11:ℤ)

variable {s : ForceFrame} {T : ℝ → ℝ} {m a p q G u v : ℝ}

theorem ForceFrame.costs (hs : s.valid) (hx : s.hit m a p q G u v)
    (hB : priorRatio a p ≤ 7*10^6)
    (ht : priorRatio a p < traceCap (observationMin p G) G) :
    priorRatio a p ∈ Icc s.b s.B ∧ 1-ratioQ p q ∈ Icc s.j s.J := by
  obtain ⟨h₁,h₂,h₃,_,_,_,_,h₄,h₅,h₆,h₇⟩ := hs
  obtain ⟨hp,hG,hL,hR,_⟩ := hx
  have hb := traced_box hp hG h₁ hL h₂ hB ht
  have hj := next_box hp hR h₃
  exact ⟨⟨h₄.trans hb.1,hb.2.trans h₅⟩,h₆.trans (sub_le_sub_left hj.2 _),
    (sub_le_sub_left hj.1 _).trans h₇⟩

theorem ForceFrame.external_bound (hs : s.valid) (hx : s.hit m a p q G u v)
    (hma : m < a) (hb : 0 ≤ priorRatio a p) (hB : priorRatio a p ≤ s.B) :
    exteriorPrice m a p q G u v ≤ s.external := by
  obtain ⟨hp,hG,hL,hR,hK,hu,hv⟩ := hx
  have hh : a ≤ s.h-s.L := by linarith only [hp.2,hL.1]
  have hm := (prior_box ⟨le_refl a,hh⟩
    (show a-m ∈ Icc (0:ℝ) s.K from ⟨sub_nonneg.mpr hma.le,hK⟩) le_rfl).2
  have hm' : 0 ≤ priorRatio m a := div_nonneg
    (sub_nonneg.mpr (measureReal_mono (Ioi_subset_Ioi hma.le))) (Geo.tpos _ _).le
  have h₁ := mul_le_mul hm (add_le_add (le_refl (1:ℝ)) hB)
    (by positivity) (hm'.trans hm)
  have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (Geo.tpos classical s.h)
    (measureReal_mono (Ioi_subset_Ioi hp.2))
  have h₃ := mul_le_mul hB (next_box hp hR hs.2.2.1).2
    (show 0 ≤ ratioQ p q from div_nonneg (Geo.tpos _ _).le (Geo.tpos _ _).le) (hb.trans hB)
  have h₄ := separation_le hG.1 hu
  have h₅ := separation_le hG.1 hv
  have hd : 8.4 ≤ separation s.g s.leftGap := le_max_left _ _
  exact add_le_add (add_le_add (omitted_less hd h₄ h₁)
    (omitted_less (by linarith only [hd]) (add_le_add h₄ le_rfl) h₂))
    (omitted_less (le_max_left _ _) h₅ h₃)

theorem ForceFrame.corner_bounds (hs : s.valid) (hx : s.hit m a p q (μ T p q-μ T a p) u v)
    (hma : m < a) (hb : priorRatio a p ∈ Icc s.b s.B) (hj : 1-ratioQ p q ∈ Icc s.j s.J) :
    mesh T a p q s.b s.j-s.deducted ≤ basement T a p q u v s.b s.j ∧
    ceiling T m a p q u v s.B s.J ≤ mesh T a p q s.B s.J+s.added := by
  have ha := hs.2.2.2.1.le
  have hn := hs.2.2.2.2.1.le
  have h₁ := ha.trans hb.1
  have h₂ := hn.trans hj.1
  have h₃ := h₁.trans hb.2
  have h₄ := h₂.trans hj.2
  have he := ForceFrame.external_bound hs hx hma h₁ hb.2
  obtain ⟨hp,hG,_,_,_,hu,hv⟩ := hx
  have hd : 3.2 ≤ baseJump s.l s.g := le_max_of_le_left (by split <;> norm_num)
  have h₅ := contact_box (show 0 ≤ μ T p q-μ T a p by linarith only [hs.1,hG.1]) hG.2 hd
    (jump_le hp.1 hG.1) h₁ h₂ hb.2 hj.2
  have h₆ := exterior_box (le_min (le_max_left _ _) (le_max_left _ _))
    (min_le_min (separation_le hG.1 hu) (separation_le hG.1 hv)) hp.2
  have h₇ := outside_box ha hs.1 hG
  have h₈ := outside_box hn hs.1 hG
  have h₉ := charge_box hs.1 hG h₃ h₄
  dsimp only [basement,ceiling,ForceFrame.deducted,ForceFrame.added]
  constructor
  · dsimp only [separation] at h₆ ⊢
    linarith only [h₅,h₆,h₇,h₈]
  linarith only [h₉,he]

theorem ForceFrame.physical (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (Wits.Gaussian.R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hs : s.valid)
    (hx : s.hit (leftN ht a) a p q (μ T p q-μ T a p) (μ T a p-μ T (leftN ht a) a)
      (Wits.Gaussian.V14.Inward.Reach.Joint.CutData.rightGap ht p q)) :
    averageForce classical T p ∈
      Icc (mesh T a p q s.b s.j-s.deducted) (mesh T a p q s.B s.J+s.added) := by
  have hb := (coefficient_range (pair ht (ho T ht).1 (hc _ ht) (he _ ht)
    hw ha hp hq hn hm).1 hw.2).2
  have h₁ := actual_trace ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  obtain ⟨h₂,h₃⟩ := ForceFrame.costs hs hx hb h₁
  obtain ⟨h₄,h₅⟩ := ForceFrame.corner_bounds hs hx (leftN_spec ht a).2.1 h₂ h₃
  obtain ⟨_,_,_,h₆,h₇,h₈,h₉,_⟩ := hs
  have h := physical_corners ht ho hc he hw ha hp hq hn hm h₆ h₇ h₈ h₉ h₂ h₃
  exact ⟨h₄.trans h.1,h.2.trans h₅⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankDistribution.lean
section
/-! Sharp real envelopes for the two input variances. The far endpoint
supplies the smaller variance and projection onto the source interval
supplies the larger one. Only the right-hand cell is reflected. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
open Outer.Debit Local.Low.Incoming
set_option maxRecDepth 38000
set_option maxHeartbeats 12500000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {l h a p q L U x y : ℝ} {s : ForceFrame}

def spanVar (c w : ℝ) := Source.variance classical (c-w) c
def minVar (l h L : ℝ) := min (spanVar l L) (spanVar h L)
def maxVar (l h U : ℝ) := spanVar (max l (min h (U/2))) U

theorem span_shift (p L : ℝ) : spanVar p L = trVar classical L (p-L/2) := by
  rw [trVar,spanVar,show p-L/2-L/2=p-L by ring,show p-L/2+L/2=p by ring]

theorem farther_variance (hp : p ∈ Icc l h) (hL : 0 < L) : minVar l h L ≤ spanVar p L := by
  rw [minVar,span_shift,span_shift,span_shift]
  rcases le_total p (L/2) with hc|hc
  · have hv : |p-L/2| ≤ |l-L/2| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hc),abs_of_nonpos (sub_nonpos.mpr (hp.1.trans hc))]
      linarith only [hp.1]
    exact (min_le_left _ _).trans (translate_order rfl hL hv)
  have hv : |p-L/2| ≤ |h-L/2| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hc),abs_of_nonneg (sub_nonneg.mpr (hc.trans hp.2))]
    linarith only [hp.2]
  exact (min_le_right _ _).trans (translate_order rfl hL hv)

theorem nearer_variance (hp : p ∈ Icc l h) (hU : 0 < U) : spanVar p U ≤ maxVar l h U := by
  rw [maxVar,span_shift,span_shift]
  apply translate_order rfl hU
  rcases le_total h (U/2) with hc|hc
  · rw [min_eq_left hc,max_eq_right (hp.1.trans hp.2),abs_of_nonpos (sub_nonpos.mpr hc),
      abs_of_nonpos (sub_nonpos.mpr (hp.2.trans hc))]
    linarith only [hp.2]
  rw [min_eq_right hc]
  rcases le_total l (U/2) with hl|hl
  · rw [max_eq_right hl,sub_self,abs_zero]
    exact abs_nonneg _
  rw [max_eq_left hl,abs_of_nonneg (sub_nonneg.mpr hl),
    abs_of_nonneg (sub_nonneg.mpr (hl.trans hp.1))]
  linarith only [hp.1]

theorem source_variance_box (hp : p ∈ Icc l h) (hw : p-a ∈ Icc L U) (hl : 0 < L) :
    Source.variance classical a p ∈ Icc (minVar l h L) (maxVar l h U) := by
  have h₁ : a < p := by linarith only [hl,hw.1]
  have h₂ := (hl.trans_le hw.1).trans_le hw.2
  have h₃ := longer (p:=classical) rfl p
  have h₄ : spanVar p L ≤ Source.variance classical a p :=
    h₃ (mem_Iio.mpr h₁) (mem_Iio.mpr (sub_lt_self p hl)) (by linarith only [hw.1])
  have h₅ : Source.variance classical a p ≤ spanVar p U :=
    h₃ (mem_Iio.mpr (sub_lt_self p h₂)) (mem_Iio.mpr h₁) (by linarith only [hw.2])
  exact ⟨(farther_variance hp hl).trans h₄,h₅.trans (nearer_variance hp h₂)⟩

def minPacket (l h L : ℝ) := max 0 (0.021^2*minVar l h L)
def maxPacket (l h U : ℝ) := min 0.0102 (0.042^2*maxVar l h U)

theorem packet_variances (ht : T ∈ classical.canonical) (w : Window T a p)
    (hs : steeper T a p) (hw : Source.variance classical a p ∈ Icc (minVar l h L) (maxVar l h U)) :
    rawMoment (centered T a p) 2 ∈ Icc (minPacket l h L) (maxPacket l h U) := by
  have h₁ := independent_copy classical w.order w.branch hs
  have h₂ : rawMoment (centered T a p) 2 = Late.signalVar classical (pieceAt T p) a p :=
    center_integral ht a p (show Continuous (fun x : ℝ => x^2) by fun_prop)
  have h₃ := (w.narrow ht).variance
  refine ⟨max_le (raw_pos _) ?_,le_min h₃ ?_⟩
  · rw [h₂]
    exact (mul_le_mul_of_nonneg_left hw.1 (sq_nonneg _)).trans h₁.1
  rw [h₂]
  exact h₁.2.trans (mul_le_mul_of_nonneg_left hw.2 (sq_nonneg _))

theorem turned_variances (ht : T ∈ classical.canonical) (w : Window T p q)
    (hs : steeper T p q) (hp : p ∈ Icc l h) (hw : q-p ∈ Icc L U) (hl : 0 < L) :
    rawMoment (Adjacent.turn (centered T p q) 0) 2 ∈ Icc
      (minPacket (-h) (-l) L) (maxPacket (-h) (-l) U) := by
  have hw' : -p- -q ∈ Icc L U := by rwa [show -p- -q=q-p by ring]
  have hv := source_variance_box ⟨neg_le_neg hp.2,neg_le_neg hp.1⟩ hw' hl
  rw [mirror_variance (p:=classical) rfl w.order] at hv
  have he : rawMoment (Adjacent.turn (centered T p q) 0) 2 = rawMoment (centered T p q) 2 := by
    rw [rawMoment,Adjacent.turn,integral_map (by fun_prop)
      (show Measurable (fun t : ℝ => t^2) by fun_prop).aestronglyMeasurable]
    simp only [zero_sub,neg_sq,rawMoment]
  rw [he]
  exact packet_variances ht w hs hv

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankStencil.lean
section
/-! From certified Hermite columns to a pressure interval for use in
the propagation. Both columns are independently valid over the whole
gap cell. The two mass corners may use different adjacent columns. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
open Local.Low.Incoming
set_option maxRecDepth 38000
set_option maxHeartbeats 13700000
set_option Elab.async false
set_option autoImplicit false

structure Stencil where
  t : ℝ
  c : Column
  d : Column

def Stencil.valid (z : Stencil) (s : ForceFrame) (b j : ℝ) :=
  0 < b ∧ 0 < j ∧ Real.log (b/j) ∈ Icc z.t (z.t+0.1) ∧
  ∀ (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ],
    Narrow ρ 0.0102 → Narrow ξ 0.0102 → ∀ G ∈ Icc s.g s.H,
      z.c.holds ρ ξ G z.t ∧ z.d.holds ρ ξ G (z.t+0.1)

def Stencil.floor (z : Stencil) (s : ForceFrame) (b j : ℝ) :=
  lowMesh z.c z.d (Real.log (b/j)) z.t b j
    (minPacket s.l s.h s.L) (maxPacket s.l s.h s.U)
    (minPacket (-s.h) (-s.l) s.R) (maxPacket (-s.h) (-s.l) s.S)

def Stencil.roof (z : Stencil) (s : ForceFrame) (b j : ℝ) :=
  highMesh z.c z.d (Real.log (b/j)) z.t b j
    (minPacket s.l s.h s.L) (maxPacket s.l s.h s.U)
    (minPacket (-s.h) (-s.l) s.R) (maxPacket (-s.h) (-s.l) s.S)

variable {T : ℝ → ℝ} {a p q b j : ℝ} {s : ForceFrame} {z u v : Stencil}

theorem stencil_mesh (ht : T ∈ classical.canonical)
    (w : Window T a p) (x : Window T p q)
    (hw : steeper T a p) (hx : steeper T p q)
    (hp : p ∈ Icc s.l s.h)
    (hG : μ T p q-μ T a p ∈ Icc s.g s.H)
    (hL : p-a ∈ Icc s.L s.U) (hR : q-p ∈ Icc s.R s.S)
    (hl : 0 < s.L) (hr : 0 < s.R)
    (hz : z.valid s b j) :
    mesh T a p q b j ∈ Icc (z.floor s b j) (z.roof s b j) := by
  letI := w.probability ht
  letI := x.probability ht
  have hμ := w.narrow ht
  have hν := narrow_turn_tight (x.narrow ht)
  have hμ' : Narrow (centered T a p) 0.011 := ⟨hμ.strip,hμ.zero,hμ.variance.trans (by norm_num)⟩
  have hν' := narrow_turn (x.narrow ht)
  have h₁ := packet_variances ht w hw (source_variance_box hp hL hl)
  have h₂ := turned_variances ht x hx hp hR hr
  obtain ⟨hb,hj,ht',hc⟩ := hz
  obtain ⟨h₃,h₄⟩ := hc _ _ hμ hν _ hG
  exact interpolated_force hμ' hν' hb hj ht' h₃ h₄ h₁ h₂

def ForceFrame.pressureLo (s : ForceFrame) (u : Stencil) := u.floor s s.b s.j-s.deducted
def ForceFrame.pressureHi (s : ForceFrame) (v : Stencil) := v.roof s s.B s.J+s.added

theorem stencil_force (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hs : s.valid) (hl : 0 < s.L) (hr : 0 < s.R)
    (hx : s.hit (leftN ht a) a p q (μ T p q-μ T a p) (μ T a p-μ T (leftN ht a) a)
      (rightGap ht p q)) (hu : u.valid s s.b s.j) (hv : v.valid s s.B s.J) :
    averageForce classical T p ∈ Icc (s.pressureLo u) (s.pressureHi v) := by
  have h₀ := ForceFrame.physical ht ho hc he hw ha hp hq hn hm hs hx
  obtain ⟨w,x⟩ := pair ht (ho _ ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have h₁ := all_slopes ht (ho _ ht).1 (hc _ ht) (he _ ht)
    hw.1 (hn.1.le.trans hw.2) ha hp hn
  have h₂ := all_slopes ht (ho _ ht).1 (hc _ ht) (he _ ht)
    (hw.1.trans hm.1.le) hw.2 hp hq hm
  obtain ⟨hc',hg,hL,hR,_⟩ := hx
  have h₃ := (stencil_mesh ht w x h₁ h₂ hc' hg hL hR hl hr hu).1
  have h₄ := (stencil_mesh ht w x h₁ h₂ hc' hg hL hR hl hr hv).2
  exact ⟨(sub_le_sub_right h₃ _).trans h₀.1,h₀.2.trans (add_le_add h₄ le_rfl)⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
