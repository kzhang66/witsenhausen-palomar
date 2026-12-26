/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBasis_M
public import WitsBenchmark.V14AdjacentStats
public import WitsBenchmark.V14AdjacentTailCells
public import WitsBenchmark.V14AdjacentTilt_M
public import WitsBenchmark.V14AdjacentTrace_M
public import WitsBenchmark.V14OuterE22Stopped
public import WitsBenchmark.V14SavingNearInduction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

-- V14AdjacentRows 5eb60755de1a3c625457d39a53de46e8f8f5acdebaf88e15711ce3fbc563a129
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

theorem row_integral (hm : MonotoneOn f (Icc ℓ r)) (hc : ContinuousOn f (Icc ℓ r))
    (hR : Continuous (R h)) (hd : ∀ x ∈ Ioo ℓ r, DifferentiableAt ℝ f x)
    (hrow : ∀ x ∈ Ioo ℓ r, HasDerivAt (R h) (0.08*(x-f x)) (f x))
    (hs : ∀ x ∈ Ioo ℓ r, deriv f x ∈ Icc 0 0.042)
    (ha : a ∈ Icc ℓ r) (he : f a = a) (hx : x ∈ Icc ℓ r) :
    R h (f x) ≤ R h a + 0.04*0.042*(x-a)^2 := by
  let G := fun v => R h (f v)-0.04*0.042*(v-a)^2
  let F := fun v => 0.08*(v-f v)*deriv f v-0.08*0.042*(v-a)
  have hG : ContinuousOn G (Icc ℓ r) :=
    (hR.comp_continuousOn hc).sub (by fun_prop)
  have hF (v : ℝ) (hv : v ∈ Ioo ℓ r) : HasDerivAt G (F v) v := by
    have hg := (hrow v hv).comp v (hd v hv).hasDerivAt
    refine HasDerivAt.congr_deriv (hg.sub ((((hasDerivAt_id' v).sub_const a).pow 2).const_mul (0.04*0.042))) (Eq.symm ?_)
    unfold F
    ring
  have hA : G a = R h a := by simp [G,he]
  suffices H : G x ≤ G a by
    rw [hA] at H
    unfold G at H
    linarith
  rcases lt_trichotomy x a with h|h|h
  · obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope G F h
      (hG.mono (Icc_subset_Icc hx.1 ha.2))
      (fun z hz => hF z (Ioo_subset_Ioo hx.1 ha.2 hz))
    have hv : z ∈ Ioo ℓ r := Ioo_subset_Ioo hx.1 ha.2 hz
    have h1 := hm (Ioo_subset_Icc_self hv) ha hz.2.le
    rw [he] at h1
    have h2 := mul_le_mul_of_nonneg_right (sub_le_sub_left h1 z) (hs z hv).1
    have h3 := mul_le_mul_of_nonpos_left (hs z hv).2 (sub_nonpos.mpr hz.2.le)
    have h4 : 0 ≤ F z := by unfold F; linarith only [h2,h3]
    rw [hz'] at h4
    rw [le_div_iff₀ (sub_pos.mpr h),zero_mul] at h4
    exact sub_nonneg.mp h4
  · rw [h]
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope G F h
    (hG.mono (Icc_subset_Icc ha.1 hx.2))
    (fun z hz => hF z (Ioo_subset_Ioo ha.1 hx.2 hz))
  have hv : z ∈ Ioo ℓ r := Ioo_subset_Ioo ha.1 hx.2 hz
  have h1 := hm ha (Ioo_subset_Icc_self hv) hz.1.le
  rw [he] at h1
  have h2 := mul_le_mul_of_nonneg_right (sub_le_sub_left h1 z) (hs z hv).1
  have h3 := mul_le_mul_of_nonneg_left (hs z hv).2 (sub_nonneg.mpr hz.1.le)
  have h4 : F z ≤ 0 := by unfold F; linarith only [h2,h3]
  rw [hz'] at h4
  rw [div_le_iff₀ (sub_pos.mpr h),zero_mul] at h4
  exact sub_nonpos.mp h4

theorem center_risks (h : y ≤ x+0.04*0.042*t^2) :
    (x < 0.16 → |t| ≤ 4.15 → y < 0.190) ∧
    (x < 0.16 → |t| ≤ 4 → y < 0.211) ∧
    (x < 0.22 → |t| ≤ 6.1 → y < 0.22+0.04*0.042*6.1^2) ∧
    (0.22+0.04*0.042*6.1^2:ℝ) < 0.283 := by
  refine ⟨fun hx ht => ?_,fun hx ht => ?_,fun hx ht => ?_,by norm_num⟩ <;>
    have he := pow_le_pow_left₀ (abs_nonneg t) ht 2 <;> rw [sq_abs] at he <;> linarith

theorem no_reach (h : t ≤ 0.08*(5.75-0.45)) : ¬0.4934 < (t-0)/(2*0.45) := by
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2*0.45)]
  linarith

theorem slope_steps (he : t = 0.04/(0.04+x)) :
    (0.4830 ≤ x → t < 0.080) ∧ (0.6157 ≤ x → t < 0.062) ∧
    (0.8090 ≤ x → t < 0.050) ∧ (0.8916 ≤ x → t < 0.045) ∧
    (0.9139 ≤ x → t < 0.043) ∧ (0.92068 ≤ x → t < 0.04164) := by
  subst t
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h <;>
    rw [div_lt_iff₀ (by linarith : 0 < 0.04+x)] <;> linarith

theorem slope_lower (he : t = 0.04/(0.04+x)) (hp : 0 < 0.04+x)
    (h : x ≤ 1.667 ∨ x ≤ 1.703 ∨ x ≤ 1.855 ∨ x ≤ 1.793) : 0.021 < t := by
  rw [he,lt_div_iff₀ hp]
  rcases h with h|h|h|h <;> linarith

theorem update_lengths (hL : L ≤ 6.1) (hq : q ≤ 5.75) :
    0.062*L ≤ 0.38 ∧ 0.062*q ≤ 0.36 ∧
    0.050*L ≤ 0.305 ∧ 0.050*q ≤ 0.29 ∧
    0.045*L ≤ 0.275 ∧ 0.045*q ≤ 0.26 ∧
    0.043*L ≤ 0.265 ∧ 0.043*q ≤ 0.25 ∧
    0.04164*(L+q) < 0.498 ∧ 0.042*(L+q) < 0.498 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem update_cells (hL : L ≤ 6.1) (hq : q ≤ 5.75) (he : B ≤ 0.04164*(L+q)) :
    (L ≤ 2.8 → B < 0.36) ∧ (L ≤ 3.5 → B < 0.39) ∧
    (L ≤ 4 → B < 0.41) ∧ (L ≤ 4.78 → B < 0.443) ∧ B < 0.498 := by
  refine ⟨fun _ => ?_,fun _ => ?_,fun _ => ?_,fun _ => ?_,?_⟩ <;> linarith
end Wits.Gaussian.V14.Adjacent

end
end

-- V14OuterE22Trial 1205183575f673efc8934602b86cfdd1162f64a44c3aadc73cfdfe7eff729a3f
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters
variable {f h : ℝ → ℝ} {a b x y : ℝ}

def excessAt (f h : ℝ → ℝ) (x y : ℝ) :=
  row 0.04 (R h) y (f x) - row 0.04 (R h) y (f y)

theorem split_trial (f h : ℝ → ℝ) (x y m : ℝ) :
    excessAt f h x y = excessAt f h x m + excessAt f h m y + 0.08*(m-y)*(f x-f m) := by
  unfold excessAt row
  ring

theorem gap_bound (hf : Branch f a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (x-y)*(f x-f y) ≤ 0.042*(x-y)^2 := by
  rcases le_total x y with h|h
  · have hv := (hf.difference hx.1 hy.2 h).2
    linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h)]
  have hv := (hf.difference hy.1 hx.2 h).2
  linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h)]

theorem refine_trial (hf : Branch f a b) (ho : ∀ x ∈ Icc a b, Opt 0.04 (R h) x (f x))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (n : ℕ) :
    2^n*(excessAt f h x y-0.00168*(x-y)^2) ≤ 0.00168*(x-y)^2 := by
  induction n generalizing x y with
  | zero =>
    have hh : 0 ≤ excessAt f h y x := sub_nonneg.mpr (ho _ hx (f y))
    have he := split_trial f h x x y
    have hv := gap_bound hf hx hy
    rw [show excessAt f h x x = 0 from sub_self _] at he
    rw [pow_zero]
    linarith only [hh,he,hv]
  | succ n ih =>
    let m := (x+y)/2
    have hm : m ∈ Icc a b := by
      unfold m
      constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
    have h₁ := ih hx hm
    have h₂ := ih hm hy
    have h₃ := mul_le_mul_of_nonneg_left (gap_bound hf hx hm)
      (by positivity : 0 ≤ (2:ℝ)^n)
    rw [split_trial f h x y m,pow_succ]
    unfold m at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃]

theorem trial_bound (hf : Branch f a b) (ho : ∀ x ∈ Icc a b, Opt 0.04 (R h) x (f x))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    row 0.04 (R h) y (f x) - row 0.04 (R h) y (f y) ≤ 0.00168*(y-x)^2 := by
  change excessAt f h x y ≤ _
  rw [show (y-x)^2 = (x-y)^2 by ring]
  by_contra! hn
  obtain ⟨n,hh⟩ := pow_unbounded_of_one_lt
    (0.00168*(x-y)^2/(excessAt f h x y-0.00168*(x-y)^2))
    (by norm_num : (1:ℝ) < 2)
  exact not_le_of_gt ((div_lt_iff₀ (sub_pos.mpr hn)).mp hh)
    (refine_trial hf ho hx hy n)
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Moment 1142c1d119ed3b939f3f17d6d7996652361513a65e4975b847d5510f1bd302a8
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Source
open Central Parameters
variable {p : Parameters} {a b s : ℝ}

def mass (p : Parameters) (a b : ℝ) := p.source.real (Ioc a b)
def shift (a x : ℝ) := x-a
def mean (p : Parameters) (a b : ℝ) := (∫ x in Ioc a b, (x-a) ∂p.source) / mass p a b
def moment (p : Parameters) (a b : ℝ) := (∫ x in Ioc a b, (x-a)^2 ∂p.source) / mass p a b
def variance (p : Parameters) (a b : ℝ) :=
  (∫ x in Ioc a b, (x-a-mean p a b)^2 ∂p.source) / mass p a b

theorem sample (p : Parameters) (a b : ℝ) :
    IntegrableOn (fun x => (x-a)^2) (Ioc a b) p.source :=
  (show Continuous (fun x : ℝ => (x-a)^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem identity (hp : p.σ = 5) (hab : a ≤ b) :
    (∫ x in Ioc a b, ((x-a)^2+a*(x-a)-25) ∂p.source) = -25*(b-a)*dens p b := by
  have hc := continuous_dens hp
  have hd (x : ℝ) : HasDerivAt (fun y => (-25*(y-a))*dens p y)
      (((x-a)^2+a*(x-a)-25)*dens p x) x := by
    convert (((hasDerivAt_id' x).sub_const a).const_mul (-25)).mul (source_d hp x) using 1
    ring
  rw [integrate_density p _ hab,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem centered (hp : p.σ = 5) (hab : a ≤ b) (hs : s ≤ b-a) :
    (∫ x in Ioc a b, (a+s)*((x-a)^2-s*(x-a))-(50*(x-a)-25*s) ∂p.source) ≤ 0 := by
  have hc := continuous_dens hp
  let F := fun y => -25*((y-a)^2-s*(y-a))*dens p y
  let f := fun x => (x*((x-a)^2-s*(x-a))-(50*(x-a)-25*s))*dens p x
  have hd (x : ℝ) : HasDerivAt F (f x) x := by
    have h := (hasDerivAt_id' x).sub_const a
    refine HasDerivAt.congr_deriv ((((h.fun_pow 2).fun_sub (h.const_mul s)).const_mul (-25)).fun_mul (source_d hp x)) (Eq.symm ?_)
    unfold f
    ring
  have hi : IntervalIntegrable f volume a b :=
    Continuous.intervalIntegrable (by unfold f;fun_prop) _ _
  rw [integrate_density p _ hab]
  refine le_trans (b:=∫ x in a..b, f x)
    (intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _) hi ?_) ?_
  · intro x hx
    apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg ..)
    linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sq_nonneg (x-a-s))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  have h₀ : 0 ≤ (b-a)^2-s*(b-a) := by
    linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hab)]
  have h₁ : F a = 0 := by simp [F]
  rw [h₁,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h₀)
    (gaussianPDFReal_nonneg ..)
end Debit.Source

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Variance 4bb581e992bb49bfc0cb491ad65c47b7b5a3ce8ccb71bee4cf84f4da949d3ab2
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Source
open Central Parameters
variable {p : Parameters} {a b : ℝ}

theorem pos (p : Parameters) (h : a < b) : 0 < mass p a b := interval_mass_pos p h
theorem mean_nonneg (p : Parameters) (h : a < b) : 0 ≤ mean p a b := by
  exact div_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ hx =>
    sub_nonneg.mpr hx.1.le) (pos p h).le

theorem range (hp : p.σ = 5) (ha : 0 < a) (hab : a < b) : mean p a b ≤ 25/a := by
  rw [mean,div_le_iff₀ (pos _ hab),mul_comm]
  exact gaussian_excess hp ha hab.le

theorem normalized (p : Parameters) (hab : a < b) :
    (∫ x in Ioc a b, x-a ∂p.source) = mean p a b * mass p a b ∧
    (∫ x in Ioc a b, (x-a)^2 ∂p.source) = moment p a b * mass p a b := by
  unfold mean moment
  rw [div_mul_cancel₀ _ (pos _ hab).ne',div_mul_cancel₀ _ (pos _ hab).ne']
  exact ⟨rfl,rfl⟩

theorem relation (hp : p.σ = 5) (hab : a < b) :
    moment p a b + a*mean p a b + 25*(b-a)*dens p b / mass p a b = 25 := by
  have h := identity hp hab.le
  have hi := excess_integrable p a b
  have hi' : IntegrableOn (fun x => (x-a)^2+a*(x-a)) (Ioc a b) p.source :=
    (sample p a b).add (hi.const_mul a)
  rw [integral_sub hi' (integrable_const _),
    integral_add (sample p a b) (hi.const_mul a),integral_const_mul,setIntegral_const,smul_eq_mul,
    (normalized p hab).1,(normalized p hab).2] at h
  apply (mul_left_inj' (pos p hab).ne').mp
  rw [add_mul,div_mul_cancel₀ _ (pos p hab).ne']
  unfold mass at h ⊢
  linarith only [h]

theorem second_moment (hp : p.σ = 5) (ha : 0 < a) (hab : a < b) :
    moment p a b ≤ 2*(mean p a b)^2 := by
  let s := 2*mean p a b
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
    have hh : 0 < a+s := add_pos_of_pos_of_nonneg ha (mul_nonneg (by norm_num) (mean_nonneg p hab))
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

theorem variance_formula (p : Parameters) (hab : a < b) :
    variance p a b = moment p a b-(mean p a b)^2 := by
  let s := mean p a b
  have hi := excess_integrable p a b
  have hg : Integrable (fun x => (x-a)^2-(2*s)*(x-a)) (p.source.restrict (Ioc a b)) :=
    (sample p a b).sub (hi.const_mul (2*s))
  unfold variance
  simp_rw [show ∀ x : ℝ, (x-a-mean p a b)^2 = (x-a)^2-(2*s)*(x-a)+s^2 from
    fun x => by unfold s;ring]
  rw [integral_add hg (integrable_const _),integral_sub (sample p a b) (hi.const_mul _),
    integral_const_mul,setIntegral_const,smul_eq_mul,(normalized p hab).1,
    (normalized p hab).2,div_eq_iff (pos _ hab).ne']
  unfold s mass
  ring

theorem variance_excess (hp : p.σ = 5) (ha : 0 < a) (hab : a < b) :
    variance p a b ≤ (mean p a b)^2 := by
  rw [variance_formula p hab]
  linarith only [second_moment hp ha hab]
end Debit.Source

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Branch 58d146ca3553859ddbfdb7323446f7be1e82103b0067bfd22d706fdd59990e2f
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Wits.Dual Local.Low
variable {f h T : ℝ → ℝ} {a b x y μ : ℝ} {p : Parameters}

theorem curvature (ht : Remote.Policy p T h) (hf : Branch f a b)
    (he : EqOn T f (Ioo a b)) (hx : x ∈ Ioo a b) :
    deriv (deriv (R h)) (f x)/2 = p.k^2*(1/deriv f x-1) ∧
      0 < deriv (deriv (R h)) (f x)/2 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hc : Continuous h := by rw [ht.fit];exact post_cont _
  have hA := risk_analytic hc (by linarith [p.hs] : 0 ≤ 2*p.σ) ht.recv
  let F := inverseState (p.k^2) (R h)
  have hd : HasDerivAt F (1+(2*p.k^2)⁻¹*deriv (deriv (R h)) (f x)) (f x) :=
    (hasDerivAt_id' _).add (((hA _).deriv.differentiableAt.hasDerivAt).const_mul _)
  have h₀ : F ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    rw [Function.comp_apply,←he hz]
    exact inverse_state p.Kpos hA (ht.opt z)
  have hh := (hd.comp x (hf.derivs x hx).1.hasDerivAt).deriv.symm.trans h₀.deriv_eq
  rw [deriv_id] at hh
  have hg : 0 < deriv f x := lt_of_le_of_ne (hf.derivs x hx).2.1 (by
    intro hn
    rw [←hn,mul_zero] at hh
    exact zero_ne_one hh)
  have hk := p.Kpos
  have eq : deriv (deriv (R h)) (f x)/2 = p.k^2*(1/deriv f x-1) := by
    field_simp at hh ⊢
    grind
  rw [eq]
  exact ⟨rfl,mul_pos hk (sub_pos.mpr ((lt_div_iff₀ hg).mpr (by linarith only [(hf.derivs x hx).2.2])))⟩

theorem realizes (p : Parameters) (hf : Branch f a b) (ha : a < b) :
    ∃ t ∈ Icc a b, f t = intervalMean p f a b := by
  have hl := mean_lower ha (hf.integrable p)
    (a:=f a) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact sub_nonneg.mp (hf.difference le_rfl hy.2 hy.1.le).1)
  have hu : intervalMean p f a b ≤ f b := by
    have hh : (∫ x in Ioc a b, f x ∂p.source) ≤ ∫ _ in Ioc a b, f b ∂p.source := by
      apply integral_mono_ae (hf.integrable p) (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact sub_nonneg.mp (hf.difference hy.1.le le_rfl hy.2).1
    rw [setIntegral_const,smul_eq_mul,mul_comm] at hh
    exact (div_le_iff₀ (interval_mass_pos p ha)).mpr hh
  exact intermediate_value_Icc ha.le hf.continuous ⟨hl,hu⟩

theorem linear_test (hf : Branch f a b) (ho : ∀ x ∈ Icc a b, Opt 0.04 (R h) x (f x))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc a b) (he : f t = μ) :
    row 0.04 (R h) y μ + 0.08*(t-y)*(f x-μ) ≤
      row 0.04 (R h) y (f y)+0.00168*(y-x)^2 := by
  have hh := ho t ht (f x)
  rw [he] at hh
  have hu := trial_bound hf ho hx hy
  unfold row at hh hu ⊢
  linarith only [hh,hu]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Lipschitz c41df3ae41aed33484f465a59304be09c80ad8abb453db3d14841884b66686e6
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {x y : ℝ}

theorem min_pos (ht : Remote.Policy p T h) (x : ℝ) : 0 ≤ minimum (p.k^2) (R h) x := by
  rw [minimum_achieved (ht.opt x)]
  exact add_nonneg (mul_nonneg p.Kpos.le (sq_nonneg _)) (R_nn _ _)

def radius (p : Parameters) (h : ℝ → ℝ) (x : ℝ) :=
  Real.sqrt (minimum (p.k^2) (R h) x / p.k^2)

theorem radius_sq (ht : Remote.Policy p T h) (x : ℝ) :
    (radius p h x)^2 = (T x-x)^2 + R h (T x) / p.k^2 := by
  rw [radius,Real.sq_sqrt (div_nonneg (min_pos ht x) p.Kpos.le),
    minimum_achieved (ht.opt x),row,add_div,mul_div_cancel_left₀ _ p.Kpos.ne']

theorem radius_compare (ht : Remote.Policy p T h) (x y : ℝ) :
    radius p h y ≤ radius p h x+|x-y| := by
  have he := radius_sq ht x
  have hu : |T x-x| ≤ radius p h x := by
    rw [radius]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,←Real.sq_sqrt (div_nonneg (min_pos ht x) p.Kpos.le)]
    exact le_trans (le_add_of_nonneg_right (div_nonneg (R_nn h (T x)) p.Kpos.le)) he.symm.le
  have ht' := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le (T x) x y) 2
  rw [sq_abs] at ht'
  have hv : 0 ≤ radius p h x := Real.sqrt_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [minimum_achieved (ht.opt y)]
  apply le_trans (div_le_div_of_nonneg_right (ht.opt y (T x)) p.Kpos.le)
  rw [row,add_div,mul_div_cancel_left₀ _ p.Kpos.ne']
  linarith only [he,ht',sq_abs (T x-x),mul_le_mul_of_nonneg_right hu (abs_nonneg (x-y))]

theorem radius_lipschitz (ht : Remote.Policy p T h) (x y : ℝ) :
    |Real.sqrt (minimum (p.k^2) (R h) x / p.k^2) -
      Real.sqrt (minimum (p.k^2) (R h) y / p.k^2)| ≤ |x-y| := by
  change |radius p h x-radius p h y| ≤ _
  rw [abs_le]
  constructor <;> linarith only [radius_compare ht x y,radius_compare ht y x,abs_sub_comm x y]

theorem score_root (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04) (x : ℝ) :
    Real.sqrt (minimum (p.k^2) (R h) x) = 0.2*radius p h x := by
  rw [radius,Real.sqrt_div (min_pos ht x),hk,show Real.sqrt 0.04 = 0.2 from
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  ring

theorem tangent (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04)
    (hm : 0.8738 ≤ minimum (p.k^2) (R h) 40.81)
    {d : ℝ} (hd : 0 ≤ d) (hx : 40.81 ≤ x) :
    2*d*(Real.sqrt 0.8738-0.2*(x-40.81))-d^2 ≤ Remote.score p T h x := by
  have h₁ := Real.sqrt_le_sqrt hm
  have h₂ := radius_compare ht x 40.81
  rw [abs_of_nonneg (sub_nonneg.mpr hx)] at h₂
  have he : Real.sqrt 0.8738-0.2*(x-40.81) ≤ Real.sqrt (minimum (p.k^2) (R h) x) := by
    rw [score_root ht hk] at h₁ ⊢
    linarith only [h₁,h₂]
  change _ ≤ row (p.k^2) (R h) x (T x)
  rw [←minimum_achieved (ht.opt x)]
  linarith only [mul_le_mul_of_nonneg_left he hd,Real.sq_sqrt (min_pos ht x),
    sq_nonneg (d-Real.sqrt (minimum (p.k^2) (R h) x))]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22LateRatio 0bcf9500aa68b9444ac9fc05a57897a161f65b0eafcc83b09f8a572da87b0637
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters Central Rows
variable {p : Parameters}

theorem scaled_low :
    7002 * (scaled 49.4 - scaled 31.90) < scaled 49.4 - scaled 24.17 := by
  have h₀ := (area_bound (x:=49400) (a:=6266570686577501256039092)
    (b:=6266570686577501256039096) (by decide +kernel)).2
  have h₁ := (area_bound (x:=31900) (a:=6266570685467766888012777)
    (b:=6266570685467766888012781) (by decide +kernel)).1
  have h₂ := (area_bound (x:=24170) (a:=6266562300866574570039772)
    (b:=6266562300866574570039776) (by decide +kernel)).2
  rw [show coord 49400 = 49.4 by norm_num [coord]] at h₀
  rw [show coord 31900 = 31.90 by norm_num [coord]] at h₁
  rw [show coord 24170 = 24.17 by norm_num [coord]] at h₂
  push_cast at h₀ h₁ h₂
  linarith only [h₀,h₁,h₂]

theorem ratio_low (hp : p.σ = 5) : 7000 < Q p 24.17 / Q p 31.90 - 1 := by
  have hh : 7002*(Q p 31.90-Q p 49.4) < Q p 24.17-Q p 49.4 := by
    rw [Gap.amount hp (by norm_num),Gap.amount hp (by norm_num : (24.17:ℝ) ≤ 49.4),mul_left_comm]
    exact mul_lt_mul_of_pos_left scaled_low (massUnit_pos p)
  have h₁ := (div_lt_iff₀ (Q_pos _ _)).mp (Q_small hp)
  have h₂ : Q p 40.99 ≤ Q p 31.90 := measureReal_mono (Ioi_subset_Ioi (by norm_num))
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (Q_pos _ _)]
  linarith only [hh,h₁,h₂,Q_pos p 31.90]

theorem scaled_high :
    scaled 49.4-scaled 31.90 < 537410*(scaled 49.4-scaled 40.81) := by
  have h₀ := (area_bound (x:=49400) (a:=6266570686577501256039092)
    (b:=6266570686577501256039096) (by decide +kernel)).1
  have h₁ := (area_bound (x:=31900) (a:=6266570685467766888012777)
    (b:=6266570685467766888012781) (by decide +kernel)).1
  have h₂ := (area_bound (x:=40810) (a:=6266570686577499191065244)
    (b:=6266570686577499191065248) (by decide +kernel)).2
  rw [show coord 49400 = 49.4 by norm_num [coord]] at h₀
  rw [show coord 31900 = 31.90 by norm_num [coord]] at h₁
  rw [show coord 40810 = 40.81 by norm_num [coord]] at h₂
  push_cast at h₀ h₁ h₂
  linarith only [h₀,h₁,h₂]

theorem ratio_high (hp : p.σ = 5) : Q p 31.90 / Q p 40.81 < 537410 := by
  have hh : Q p 31.90-Q p 49.4 < 537410*(Q p 40.81-Q p 49.4) := by
    rw [Gap.amount hp (by norm_num),Gap.amount hp (by norm_num : (40.81:ℝ) ≤ 49.4),mul_left_comm]
    exact mul_lt_mul_of_pos_left scaled_high (massUnit_pos p)
  rw [div_lt_iff₀ (Q_pos _ _)]
  linarith only [hh,Q_pos p 49.4]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Mass e03522ec24da6de4c51721d12349814d7ed577b52d4375b9cb8d87a3b00ced1a
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Source
open Central Parameters Rows
variable {p : Parameters} {a b : ℝ}

theorem end_cost (hp : p.σ = 5) (x : ℝ) :
    dens p x = massUnit p * ((unitsH:ℝ) / Real.exp (x^2/50)) := by
  have h := dens_change hp 0 x
  rw [zero_add,mul_zero,zero_mul,zero_add,neg_div,Real.exp_neg] at h
  rw [h,massUnit,div_mul_div_cancel₀ units_positive.ne',div_eq_mul_inv (dens p 0),mul_comm]

theorem at4081 (hp : p.σ = 5) : dens p 40.81 ≤ massUnit p*3430000000 := by
  have h := exp_floor 66618244 292380000000000000000000000000 (by decide +kernel)
  rw [show ((66618244:ℤ):ℝ)/2000000 = 40.81^2/50 by norm_num] at h
  push_cast at h
  rw [end_cost hp]
  apply mul_le_mul_of_nonneg_left _ (massUnit_pos p).le
  rw [div_le_iff₀ (Real.exp_pos _),unitsH]
  push_cast
  linarith only [h]

theorem at494 (hp : p.σ = 5) : dens p 49.4 ≤ massUnit p*640 := by
  have h := exp_floor 97614400 1572700000000000000000000000000000000 (by decide +kernel)
  rw [show ((97614400:ℤ):ℝ)/2000000 = 49.4^2/50 by norm_num] at h
  push_cast at h
  rw [end_cost hp]
  apply mul_le_mul_of_nonneg_left _ (massUnit_pos p).le
  rw [div_le_iff₀ (Real.exp_pos _),unitsH]
  push_cast
  linarith only [h]

theorem interval_bound (hp : p.σ = 5) (ha : a ≤ 32.04) (hb : 40.81 ≤ b) :
    massUnit p * 923000000000000 ≤ mass p a b := by
  have h₁ := (area_bound (x:=32040) (a:=6266570685653552376589366)
    (b:=6266570685653552376589370) (by decide +kernel)).2
  have h₂ := (area_bound (x:=40810) (a:=6266570686577499191065244)
    (b:=6266570686577499191065248) (by decide +kernel)).1
  rw [show coord 32040 = 32.04 by norm_num [coord]] at h₁
  rw [show coord 40810 = 40.81 by norm_num [coord]] at h₂
  push_cast at h₁ h₂
  have h := cell_mass hp (by linarith : a ≤ b)
  rw [cellLaw,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at h
  unfold mass Measure.real
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (massUnit_pos p).le
  linarith only [h₁,h₂,scaled_mono ha,scaled_mono hb]

theorem suffix_bound (hp : p.σ = 5) (hb : 49.4 ≤ b) :
    massUnit p * 2060000000 ≤ mass p 40.81 b := by
  have h₁ := (area_bound (x:=49400) (a:=6266570686577501256039092)
    (b:=6266570686577501256039096) (by decide +kernel)).1
  have h₂ := (area_bound (x:=40810) (a:=6266570686577499191065244)
    (b:=6266570686577499191065248) (by decide +kernel)).2
  rw [show coord 49400 = 49.4 by norm_num [coord]] at h₁
  rw [show coord 40810 = 40.81 by norm_num [coord]] at h₂
  push_cast at h₁ h₂
  have h := cell_mass hp (by linarith : 40.81 ≤ b)
  rw [cellLaw,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at h
  unfold mass Measure.real
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (massUnit_pos p).le
  linarith only [h₁,h₂,scaled_mono hb]
end Debit.Source

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Moments 9f0e034dd4fe7dd5f79900ca5d788bf9606a2472c69f2ac59373c0573cc3961d
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Source
open Central Parameters Rows
variable {p : Parameters} {a b c : ℝ}

theorem terminal (hp : p.σ = 5) (ha : 1 ≤ c-a) (hc : 25 ≤ c) (hb : c ≤ b) :
    (b-a)*dens p b ≤ (c-a)*dens p c := by
  let t := (2*c*(b-c)+(b-c)^2)/50
  have hd := dens_change hp c (b-c)
  rw [add_sub_cancel,neg_div,Real.exp_neg] at hd
  have h₀ : b-c ≤ t := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hb),sq_nonneg (b-c)]
  have h₁ : b-c+1 ≤ Real.exp t := le_trans (by linarith only [h₀]) (Real.add_one_le_exp t)
  have h₂ : b-a ≤ (c-a)*Real.exp t := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (by linarith only [ha] : 0 ≤ c-a),
      mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hb)]
  rw [hd,←mul_assoc,←div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (Real.exp_pos _)).mpr h₂) (gaussianPDFReal_nonneg ..)

theorem truncated (hp : p.σ = 5) (ha : a ∈ Icc (31.90:ℝ) 32.04) (hb : 40.81 ≤ b) :
    0.742 < mean p a b ∧ mean p a b ≤ 25/a ∧ variance p a b < 0.62 := by
  have hab : a < b := by linarith only [ha.2,hb]
  have ha' : 0 < a := by linarith only [ha.1]
  have hm := mean_nonneg p hab
  have hr := range hp ha' hab
  have hs : 25*(b-a)*dens p b / mass p a b ≤ 0.001 := by
    rw [div_le_iff₀ (pos _ hab)]
    have h₁ := terminal hp (a:=a) (by linarith only [ha.2]) (by norm_num) hb
    have h₂ := mul_le_mul_of_nonneg_right
      (by linarith only [ha.1] : 40.81-a ≤ 8.91) (show 0 ≤ dens p 40.81 from gaussianPDFReal_nonneg ..)
    linarith only [h₁,h₂,interval_bound hp ha.2 hb,at4081 hp,massUnit_pos p]
  refine ⟨?_,hr,?_⟩
  · by_contra! h
    have hc : a*mean p a b ≤ 32.04*0.742 := mul_le_mul ha.2 h hm (by norm_num)
    linarith only [hs,relation hp hab,second_moment hp ha' hab,
      pow_le_pow_left₀ hm h 2,hc]
  have hu : mean p a b ≤ 25/31.90 := hr.trans (div_le_div_of_nonneg_left
    (by norm_num) (by norm_num) ha.1)
  exact (variance_excess hp ha' hab).trans_lt ((pow_le_pow_left₀ hm hu 2).trans_lt (by norm_num))

theorem suffix (hp : p.σ = 5) (hb : 49.4 ≤ b) :
    0.59 < mean p 40.81 b ∧ mean p 40.81 b ≤ 25/40.81 ∧ variance p 40.81 b < 0.38 := by
  have hab : 40.81 < b := by linarith only [hb]
  have hm := mean_nonneg p hab
  have hr := range hp (by norm_num) hab
  have hs : 25*(b-40.81)*dens p b / mass p 40.81 b ≤ 0.001 := by
    rw [div_le_iff₀ (pos _ hab)]
    have h₁ := terminal hp (a:=40.81) (by norm_num) (by norm_num) hb
    linarith only [h₁,suffix_bound hp hb,at494 hp,massUnit_pos p]
  refine ⟨?_,hr,?_⟩
  · by_contra! h
    linarith only [hs,relation hp hab,second_moment hp (by norm_num) hab,
      pow_le_pow_left₀ hm h 2,h]
  exact (variance_excess hp (by norm_num) hab).trans_lt
    ((pow_le_pow_left₀ hm hr 2).trans_lt (by norm_num))
end Debit.Source

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Suffix 98c5a2ee84ebad4d3b4bee010fe09be62b7798f4b880c2230c63f11877985f75
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Source
open Central Parameters Rows
variable {p : Parameters} {a b : ℝ}

def excess (p : Parameters) (a : ℝ) := (∫ x in Ioi a, x-a ∂p.source) / Q p a
def spread (p : Parameters) (a : ℝ) := (∫ x in Ioi a, (x-a-excess p a)^2 ∂p.source) / Q p a

theorem exhaust (p : Parameters) {f : ℝ → ℝ} (a : ℝ) (hi : Integrable f p.source) :
    Tendsto (fun b => ∫ x in Ioc a b, f x ∂p.source) atTop (𝓝 (∫ x in Ioi a, f x ∂p.source)) := by
  apply (intervalIntegral_tendsto_integral_Ioi a hi.integrableOn tendsto_id).congr'
  filter_upwards [eventually_ge_atTop a] with b hb
  exact intervalIntegral.integral_of_le hb

theorem mass_limit (p : Parameters) (a : ℝ) :
    Tendsto (mass p a) atTop (𝓝 (Q p a)) := by
  have hh := exhaust p a (integrable_const (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hh
  exact hh

theorem integrable (p : Parameters) (a : ℝ) : MemLp (fun x => x-a) 2 p.source := by
  have hx := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr p.source_moment.1
  exact hx.sub (memLp_const a)

theorem mean_limit (p : Parameters) (a : ℝ) :
    Tendsto (mean p a) atTop (𝓝 (excess p a)) :=
  (exhaust p a ((integrable p a).integrable (by norm_num))).div (mass_limit p a) (Q_pos p a).ne'

theorem spread_limit (p : Parameters) (a : ℝ) :
    Tendsto (variance p a) atTop (𝓝 (spread p a)) := by
  let s := excess p a
  have hi := (integrable p a).integrable (by norm_num)
  have hq := (integrable p a).integrable_sq
  have hg : Integrable (fun x => (x-a)^2-(2*s)*(x-a)) p.source := hq.sub (hi.const_mul (2*s))
  have he : spread p a = (∫ x in Ioi a, (x-a)^2 ∂p.source)/Q p a-(excess p a)^2 := by
    unfold spread
    simp_rw [show ∀ x : ℝ, (x-a-excess p a)^2 = (x-a)^2-(2*s)*(x-a)+s^2 from
      fun x => by unfold s;ring]
    rw [integral_add hg.integrableOn (integrable_const _),
      integral_sub hq.integrableOn (hi.integrableOn.const_mul _),
      integral_const_mul,setIntegral_const,smul_eq_mul]
    change (_ + Q p a*s^2)/_ = _
    unfold s excess
    have := (Q_pos p a).ne'
    field_simp
    ring
  rw [he]
  apply (((exhaust p a hq).div (mass_limit p a) (Q_pos p a).ne').sub
    ((mean_limit p a).pow 2)).congr'
  filter_upwards [eventually_gt_atTop a] with b hb
  exact (variance_formula p hb).symm

theorem limits (hp : p.σ = 5) (ha : 0 < a) :
    0 ≤ excess p a ∧ excess p a ≤ 25/a ∧ spread p a ≤ (excess p a)^2 := by
  refine ⟨ge_of_tendsto (mean_limit p a) ?_,le_of_tendsto (mean_limit p a) ?_,
    le_of_tendsto_of_tendsto (spread_limit p a) ((mean_limit p a).pow 2) ?_⟩
  · filter_upwards [eventually_gt_atTop a] with b hb using mean_nonneg p hb
  · filter_upwards [eventually_gt_atTop a] with b hb using range hp ha hb
  filter_upwards [eventually_gt_atTop a] with b hb using variance_excess hp ha hb

theorem suffix_moments (hp : p.σ = 5) :
    0.59 ≤ excess p 40.81 ∧ excess p 40.81 ≤ 25/40.81 ∧ spread p 40.81 < 0.38 := by
  obtain ⟨hl,hu,hs⟩ := limits hp (by norm_num : (0:ℝ) < 40.81)
  refine ⟨ge_of_tendsto (mean_limit p _) ?_,hu,hs.trans_lt
    ((pow_le_pow_left₀ hl hu 2).trans_lt (by norm_num))⟩
  filter_upwards [eventually_ge_atTop (49.4:ℝ)] with b hb using (suffix hp hb).1.le
end Debit.Source

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22LateRaw 7ebba7527b0744c3c58b63266b073449f567fe0c7de973e062e35a471e8a1d42
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Gap.Lift

def pt (x : ℤ) := (x:ℝ)/4000
def level (p : ℤ) := (p:ℝ)/1000000000000
def U : ℤ := 1000000000000000

def aNum (x y : ℤ) := (146000000-105*x)*e (-210*y)+10^21
def aDen (y : ℤ) := 147000000*e (-210*y)
def beam (x : ℤ) := e (8153*(x-16306)/2)
def damp (x : ℤ) := e (2100*(x+6600))
def rad (y : ℤ) := e (-(y^2)/16)
def n₁ (x y : ℤ) := 69636*beam x*aDen y
def v₁ (x y : ℤ) := aNum x y*10^16+n₁ x y
def sqrtPrice (x y : ℤ) :=
  (757*10^8*n₁ x y-4000000*v₁ x y)*damp x-246300000000*U*v₁ x y

def pass₁ (x y price : ℤ) : Bool :=
  0 < aNum x y && 0 < aDen y && 0 < damp x && 0 < v₁ x y &&
    price*10^40*(v₁ x y*damp x)^2 ≤ 10^12*39894*rad y*(max (sqrtPrice x y) 0)^2

def height (x : ℤ) := e (4435*(x+17740))
def distance (x y : ℤ) := max (max x (-y)) 0
def crest (x y : ℤ) := e ((distance x y)^2/16)
def n₂ (x y : ℤ) := 537410*aNum (x+35480) (y+35480)*U
def v₂ (x y : ℤ) := n₂ x y+height x*aDen (y+35480)

def pass₂ (x y price : ℤ) : Bool :=
  0 < aNum (x+35480) (y+35480) && 0 < aDen (y+35480) &&
    0 < v₂ x y && 0 < crest x y &&
    10^12*88704^2*39895*U*n₂ x y ≤ price*10^13*crest x y*v₂ x y

structure Piece where
  len : ℤ
  price : ℤ

def accepted (up : Bool) (x : ℤ) (p : Piece) :=
  0 < p.len && (if up then pass₂ x (x+p.len) p.price else pass₁ x (x+p.len) p.price)

def chain (up : Bool) (x y : ℤ) : List Piece → Bool
  | [] => x == y
  | p::l => accepted up x p && chain up (x+p.len) y l

def total : List Piece → ℤ
  | [] => 0
  | p::l => p.len*p.price + total l

def tested (up : Bool) (x y z : ℤ) (l : List Piece) :=
  chain up x y l && (total l == z)
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22LateData 19aa00ae5c7a2a913a78f61b3c60c6b7780f165d8e27a6549c6b272775d09aca
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Gap.Lift
variable {p : Parameters} {x y : ℤ} {w : ℝ}

def A (t : ℝ) := 1+0.0012*(Real.exp (0.42*t)-1-0.42*t)/0.42^2
def b (t : ℝ) := 7000*0.9948*Real.exp (8.153*(t-8.153/2))
def previous (t : ℝ) := 7.57*b t/(A t+b t)
def adverse (t : ℝ) := 8*(1+8.65/4.2)/0.994*Real.exp (-4.2*(t+1.65))
def gain (t : ℝ) := max (previous t-0.0004-adverse t) 0
def lowerRisk (t : ℝ) := gaussianPDFReal 0 1 t*(gain t)^2

def B (p : Parameters) (t : ℝ) :=
  Q p 31.90/Q p 40.81*A (t+8.87)*Real.exp (-8.87*(t+8.87/2))
def upperRisk (p : Parameters) (t : ℝ) :=
  (8.87+0.0004)^2*(gaussianPDFReal 0 1 t*(B p t/(1+B p t)))

theorem A_eq (t : ℝ) : A t = 1+(Real.exp (0.42*t)-1-0.42*t)/147 := by
  unfold A
  ring

theorem A_one (t : ℝ) : 1 ≤ A t := by
  rw [A_eq]
  linarith only [Real.add_one_le_exp (0.42*t)]

theorem A_pos (t : ℝ) : 0 < A t := lt_of_lt_of_le zero_lt_one (A_one t)
theorem b_pos (t : ℝ) : 0 < b t := by unfold b; positivity
theorem B_pos (p : Parameters) (t : ℝ) : 0 < B p t :=
  mul_pos (mul_pos (div_pos (Q_pos _ _) (Q_pos _ _)) (A_pos _)) (Real.exp_pos _)

theorem lower_cont : Continuous lowerRisk := by
  have h (x : ℝ) : A x + b x ≠ 0 := (add_pos (A_pos x) (b_pos x)).ne'
  have ha : Continuous A := by unfold A; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  unfold lowerRisk gain previous adverse gaussianPDFReal
  fun_prop (disch := exact h)

theorem upper_cont (p : Parameters) : Continuous (upperRisk p) := by
  have h (x : ℝ) : 1+B p x ≠ 0 := (add_pos zero_lt_one (B_pos p x)).ne'
  have hb : Continuous (B p) := by unfold B A; fun_prop
  unfold upperRisk gaussianPDFReal
  fun_prop (disch := exact h)

theorem divided (n k : ℤ) (hk : 0 < k) : ((n/k:ℤ):ℝ)*k ≤ n := by
  exact_mod_cast Int.ediv_mul_le n hk.ne'

theorem nonneg (n : ℤ) : 0 ≤ (e n:ℝ) := by unfold e; positivity

theorem reciprocal {p : ℤ} (hp : 0 < p) (he : ex p ≤ Real.exp (-w)) :
    Real.exp w ≤ (U:ℝ)/p := by
  have hn : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [Real.exp_neg,←one_div] at he
  rw [ex,div_le_div_iff₀ (by norm_num) (Real.exp_pos _)] at he
  rw [le_div_iff₀ hn]
  unfold U
  push_cast
  linarith only [he]

theorem A_high (hw : w ∈ Icc (pt x) (pt y)) (ha : 0 < aDen y) :
    A w ≤ (aNum x y:ℝ)/(aDen y:ℝ) := by
  have he : 0 < e (-210*y) := by unfold aDen at ha;omega
  have hp : 0 < (e (-210*y):ℝ) := by exact_mod_cast he
  have ht := reciprocal he ((down _).trans (Real.exp_le_exp.mpr
    (show ((-210*y:ℤ):ℝ)/2000000 ≤ -(0.42*w) by
      have hh := hw.2
      unfold pt at hh
      push_cast
      linarith only [hh])))
  have hl := hw.1
  unfold pt at hl
  rw [A_eq]
  unfold aNum aDen U at *
  push_cast at ht ⊢
  rw [le_div_iff₀ (by positivity)] at ht ⊢
  linarith only [ht,mul_le_mul_of_nonneg_right hl hp.le]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22LateBeam 246f257822b612cb435a1b31760ea0f23ec0088c8622d4f99322265c8960ccac
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Gap.Lift
variable {x y : ℤ} {w : ℝ}

theorem beam_floor (hw : pt x ≤ w) :
    ex (beam x) ≤ Real.exp (8.153*(w-8.153/2)) := by
  apply (down _).trans (Real.exp_le_exp.mpr _)
  have hh := divided (8153*(x-16306)) 2 (by decide)
  unfold pt at hw
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_ofNat] at hh
  linarith only [hh,hw]

theorem damp_floor (hw : pt x ≤ w) :
    ex (damp x) ≤ Real.exp (4.2*(w+1.65)) := by
  apply (down _).trans (Real.exp_le_exp.mpr _)
  unfold pt at hw
  push_cast
  linarith only [hw]

theorem rad_floor (hw : w ≤ pt y) (h : 0 ≤ w) :
    ex (rad y) ≤ Real.exp (-(w^2)/2) := by
  apply (down _).trans (Real.exp_le_exp.mpr _)
  have hh := divided (-(y^2)) 16 (by decide)
  simp only [Int.cast_neg,Int.cast_pow,Int.cast_ofNat] at hh
  unfold pt at hw
  linarith only [hh,pow_le_pow_left₀ h hw 2]

theorem density_minor (hw : w ≤ pt y) (h : 0 ≤ w) :
    0.39894*ex (rad y) ≤ gaussianPDFReal 0 1 w := by
  have he := mul_le_mul normal_low.le (rad_floor hw h) (positive _) (by positivity)
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  exact he

theorem height_floor (hw : pt x ≤ w) :
    ex (height x) ≤ Real.exp (8.87*(w+8.87/2)) := by
  apply (down _).trans (Real.exp_le_exp.mpr _)
  unfold pt at hw
  push_cast
  linarith only [hw]

theorem crest_floor (hw : w ∈ Icc (pt x) (pt y)) :
    ex (crest x y) ≤ Real.exp (w^2/2) := by
  apply (down _).trans (Real.exp_le_exp.mpr _)
  have hh := divided ((distance x y)^2) 16 (by decide)
  simp only [Int.cast_pow,Int.cast_ofNat] at hh
  have hp : 0 ≤ (distance x y:ℝ) := by unfold distance;push_cast;exact le_max_right _ _
  have hl : (distance x y:ℝ) ≤ 4000*|w| := by
    obtain ⟨hl,hr⟩ := hw
    unfold pt at hl hr
    unfold distance
    push_cast
    exact max_le (max_le (by linarith only [hl,le_abs_self w])
      (by linarith only [hr,neg_le_abs w])) (by positivity)
  linarith only [hh,pow_le_pow_left₀ hp hl 2,sq_abs w]

theorem density_major (hw : w ∈ Icc (pt x) (pt y)) (h : 0 < crest x y) :
    gaussianPDFReal 0 1 w ≤ 0.39895*((U:ℝ)/(crest x y:ℝ)) := by
  have he := reciprocal (w:=-(w^2)/2) h (by rw [neg_div,neg_neg];exact crest_floor hw)
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  exact mul_le_mul normal_high.le he (Real.exp_pos _).le (by norm_num)
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22LateGain cbaebd80fc7729142ac39b1f30ea9aa14dc1f3d3865f23ed809c3a24459c3ac6
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Gap.Lift
variable {x y : ℤ} {w : ℝ}

theorem previous_bound (hw : w ∈ Icc (pt x) (pt y))
    (ha : 0 < aDen y) (hv : 0 < v₁ x y) :
    7.57*(n₁ x y:ℝ)/(v₁ x y:ℝ) ≤ previous w := by
  have hd : 0 < (aDen y:ℝ) := by exact_mod_cast ha
  have hp : 0 < (v₁ x y:ℝ) := by exact_mod_cast hv
  have hh := (le_div_iff₀ hd).mp (A_high hw ha)
  have hn : (n₁ x y:ℝ) ≤ b w*(aDen y:ℝ)*10^16 := by
    have h := beam_floor hw.1
    unfold ex at h
    unfold n₁ b
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h hd.le]
  rw [previous,div_le_div_iff₀ hp (add_pos (A_pos w) (b_pos w))]
  rw [v₁,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hn (A_pos w).le,
    mul_le_mul_of_nonneg_right hh (b_pos w).le]

theorem adverse_bound (hw : pt x ≤ w) (hd : 0 < damp x) :
    adverse w ≤ 24.63*(U:ℝ)/(damp x:ℝ) := by
  have ht := reciprocal (w:=-4.2*(w+1.65)) hd (by rw [neg_mul,neg_neg];exact damp_floor hw)
  rw [mul_div_assoc]
  unfold adverse
  exact mul_le_mul (by norm_num) ht (Real.exp_pos _).le (by norm_num)

theorem gain_bound (hw : w ∈ Icc (pt x) (pt y))
    (ha : 0 < aDen y) (hd : 0 < damp x) (hv : 0 < v₁ x y) :
    (max (sqrtPrice x y) 0:ℤ) / (10^10*(v₁ x y:ℝ)*(damp x:ℝ)) ≤ gain w := by
  have hd' : 0 < (damp x:ℝ) := by exact_mod_cast hd
  have hv' : 0 < (v₁ x y:ℝ) := by exact_mod_cast hv
  have ha' := previous_bound hw ha hv
  have hb' := adverse_bound hw.1 hd
  have he := (div_le_iff₀ hv').mp ha'
  have hh := (le_div_iff₀ hd').mp hb'
  rw [Int.cast_max,Int.cast_zero,div_le_iff₀ (by positivity)]
  apply max_le
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ (0:ℝ))
      (by positivity : 0 ≤ 10^10*(v₁ x y:ℝ)*(damp x:ℝ)))
    unfold sqrtPrice U at *
    push_cast at hh ⊢
    linarith only [mul_le_mul_of_nonneg_right he hd'.le,mul_le_mul_of_nonneg_right hh hv'.le]
  exact mul_nonneg (le_max_right _ _) (by positivity)

theorem minor (hw : w ∈ Icc (pt x) (pt y)) (h : 0 ≤ w)
    {price : ℤ} (hc : pass₁ x y price = true) :
    level price ≤ lowerRisk w := by
  simp only [pass₁,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨_,ha⟩,hd⟩,hv⟩,hc⟩ := hc
  have he := gain_bound hw ha hd hv
  have hd' : 0 < (damp x:ℝ) := by exact_mod_cast hd
  have hv' : 0 < (v₁ x y:ℝ) := by exact_mod_cast hv
  have hm : 0 ≤ ((max (sqrtPrice x y) 0:ℤ):ℝ) := by exact_mod_cast le_max_right _ (0:ℤ)
  have ht := (Int.cast_le (R:=ℝ)).mpr hc
  refine le_trans ?_ (mul_le_mul (density_minor hw.2 h) (pow_le_pow_left₀ (by positivity) he 2)
    (sq_nonneg _) (gaussianPDFReal_nonneg ..))
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold ex level
  push_cast at ht ⊢
  linarith only [ht]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22LateUpper ec02369d73bbeba401ca8eaa9c7a1addf7767d8b333d9dff45d026fff4a74e66
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Gap.Lift
variable {p : Parameters} {x y : ℤ} {w : ℝ}

theorem odds_bound (hp : p.σ = 5) (hw : w ∈ Icc (pt x) (pt y))
    (ha : 0 < aDen (y+35480)) (hv : 0 < v₂ x y) :
    B p w / (1+B p w) ≤ (n₂ x y:ℝ)/(v₂ x y:ℝ) := by
  have hd : 0 < (aDen (y+35480):ℝ) := by exact_mod_cast ha
  have hv' : 0 < (v₂ x y:ℝ) := by exact_mod_cast hv
  have hae := A_high (w:=w+8.87) (x:=x+35480) (by
    obtain ⟨hl,hr⟩ := hw
    unfold pt at hl hr
    constructor <;> unfold pt <;> push_cast <;> linarith only [hl,hr]) ha
  have h₁ := mul_le_mul (ratio_high hp).le ((le_div_iff₀ hd).mp hae)
    (mul_pos (A_pos _) hd).le (by norm_num)
  have h₂ := height_floor hw.1
  have h₃ : (height x:ℝ)*Real.exp (-8.87*(w+8.87/2)) ≤ U := by
    rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    unfold U
    unfold ex at h₂
    push_cast
    linarith only [h₂]
  have hr := mul_le_mul_of_nonneg_right h₃
    (show 0 ≤ Q p 31.90/Q p 40.81 * A (w+8.87)*(aDen (y+35480):ℝ)
      from mul_nonneg (mul_nonneg (div_pos (Q_pos _ _) (Q_pos _ _)).le (A_pos _).le) hd.le)
  have hl := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (U:ℝ) by unfold U;norm_num)
  rw [div_le_div_iff₀ (add_pos zero_lt_one (B_pos p w)) hv']
  unfold v₂ n₂ B
  push_cast
  linarith only [hr,hl]

theorem major (hp : p.σ = 5) (hw : w ∈ Icc (pt x) (pt y))
    {price : ℤ} (hc : pass₂ x y price = true) :
    upperRisk p w ≤ level price := by
  simp only [pass₂,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨_,ha⟩,hv⟩,hd⟩,hc⟩ := hc
  have hd' : 0 < (crest x y:ℝ) := by exact_mod_cast hd
  have hv' : 0 < (v₂ x y:ℝ) := by exact_mod_cast hv
  have hu : 0 < (U:ℝ) := by unfold U;norm_num
  have hh := (Int.cast_le (R:=ℝ)).mpr hc
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (density_major hw hd) (odds_bound hp hw ha hv)
      (div_pos (B_pos p w) (add_pos zero_lt_one (B_pos p w))).le (by positivity))
    (sq_nonneg (8.87+0.0004))) ?_
  rw [←mul_div_assoc (0.39895:ℝ),div_mul_div_comm,←mul_div_assoc,div_le_iff₀ (by positivity)]
  unfold level
  push_cast at hh ⊢
  linarith only [hh]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22LateIntegral 167d557c8b5dac0284df8437586f6982c93afcaedec1f0ed17f68471d3c669d6
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
variable {p : Parameters} {x y z : ℤ} {w : ℝ} {up : Bool}

def integrand (p : Parameters) (up : Bool) (w : ℝ) :=
  if up then upperRisk p w else -lowerRisk w

def signed (up : Bool) (w : ℝ) := if up then w else -w

def interval (p : Parameters) (up : Bool) (x y z : ℤ) :=
  (∫ w in pt x..pt y, integrand p up w) ≤ signed up ((z:ℝ)/4000000000000000)

theorem integrand_cont (p : Parameters) (up : Bool) : Continuous (integrand p up) := by
  cases up
  · exact lower_cont.neg
  exact upper_cont p

theorem piece_bound (hp : p.σ = 5) (hx : up = false → 0 ≤ x)
    {a : Piece} (hc : accepted up x a = true) : interval p up x (x+a.len) (a.len*a.price) := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh : 0 < (a.len:ℝ) := by exact_mod_cast hc.1
  have hd : pt x ≤ pt (x+a.len) := by unfold pt;push_cast;linarith only [hh]
  unfold interval
  calc
    _ ≤ ∫ _ in pt x..pt (x+a.len), signed up (level a.price) := by
      refine intervalIntegral.integral_mono_on hd
        ((integrand_cont p _).intervalIntegrable _ _) intervalIntegrable_const ?_
      intro t ht
      cases up
      · have hw : 0 ≤ pt x := div_nonneg (by exact_mod_cast hx rfl) (by norm_num)
        exact neg_le_neg (minor ht (hw.trans ht.1) hc.2)
      exact major hp ht hc.2
    _ = _ := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold pt signed level
      push_cast
      split <;> ring

theorem join (p : Parameters) (up : Bool) (x m y a b z : ℤ) (h : a+b = z)
    (ha : interval p up x m a) (hb : interval p up m y b) : interval p up x y z := by
  have hi := integrand_cont p up
  unfold interval
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable _ (pt m))
    (hi.intervalIntegrable _ _)]
  refine le_trans (add_le_add ha hb) ?_
  rw [←h,Int.cast_add]
  unfold signed
  exact le_of_eq (by split <;> ring)

theorem combined (hp : p.σ = 5) (hx : up = false → 0 ≤ x)
    {L : List Piece} (h : chain up x y L = true) : interval p up x y (total L) := by
  induction L generalizing x with
  | nil =>
    rw [chain,beq_iff_eq] at h
    subst x
    simp [interval,signed,total]
  | cons a L ih =>
    rw [chain,Bool.and_eq_true] at h
    have hh : 0 < a.len := by
      have := h.1
      simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at this
      exact this.1
    exact join p up x (x+a.len) y _ _ _ (total.eq_2 a L).symm
      (piece_bound hp hx h.1) (ih (fun he => add_nonneg (hx he) hh.le) h.2)

theorem certified (hp : p.σ = 5) (hx : up = false → 0 ≤ x)
    {L : List Piece} (h : tested up x y z L = true) : interval p up x y z := by
  rw [tested,Bool.and_eq_true,beq_iff_eq] at h
  rw [←h.2]
  exact combined hp hx h.1
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22LateLo00 e0025892c2dd32aab3b6accc0ff231f66c1416ece57612e60d28f1e6a2da01fd
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo00 : List Piece := [
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 0⟩,
  ⟨160, 145⟩,
  ⟨160, 3379⟩,
  ⟨160, 13855⟩,
  ⟨160, 38138⟩,
  ⟨160, 88084⟩,
  ⟨160, 184910⟩,
  ⟨160, 366308⟩,
  ⟨160, 698877⟩,
  ⟨160, 1299772⟩,
  ⟨160, 2374283⟩,
  ⟨80, 4477469⟩,
  ⟨80, 5991641⟩,
  ⟨80, 8000794⟩,
  ⟨80, 10663493⟩,
  ⟨80, 14188288⟩,
  ⟨40, 19293581⟩,
  ⟨40, 22228225⟩,
  ⟨40, 25600531⟩,
  ⟨40, 29474747⟩,
  ⟨40, 33924405⟩,
  ⟨40, 39033614⟩,
  ⟨40, 44898561⟩,
  ⟨40, 51629197⟩,
  ⟨40, 59351148⟩,
  ⟨40, 68207895⟩,
  ⟨20, 79318419⟩,
  ⟨20, 85011141⟩,
  ⟨20, 91105702⟩,
  ⟨20, 97629957⟩,
  ⟨20, 104613646⟩,
  ⟨20, 112088502⟩,
  ⟨20, 120088408⟩,
  ⟨20, 128649517⟩,
  ⟨20, 137810394⟩,
  ⟨20, 147612195⟩,
  ⟨20, 158098806⟩,
  ⟨20, 169317023⟩,
  ⟨20, 181316749⟩,
  ⟨20, 194151176⟩,
  ⟨20, 207876974⟩,
  ⟨20, 222554560⟩,
  ⟨20, 238248280⟩,
  ⟨20, 255026658⟩,
  ⟨20, 272962662⟩,
  ⟨20, 292133981⟩,
  ⟨10, 314598718⟩,
  ⟨10, 325435082⟩,
  ⟨10, 336636536⟩,
  ⟨10, 348215547⟩,
  ⟨10, 360183924⟩,
  ⟨10, 372554899⟩,
  ⟨10, 385341050⟩,
  ⟨10, 398556447⟩,
  ⟨10, 412214438⟩,
  ⟨10, 426329987⟩,
  ⟨10, 440917261⟩,
  ⟨10, 455992159⟩,
  ⟨10, 471569755⟩,
  ⟨10, 487666923⟩,
  ⟨10, 504299642⟩,
  ⟨10, 521485860⟩,
  ⟨10, 539242528⟩,
  ⟨10, 557588655⟩,
  ⟨10, 576542267⟩,
  ⟨10, 596123561⟩,
  ⟨10, 616351560⟩,
  ⟨10, 637247744⟩,
  ⟨10, 658832300⟩,
  ⟨10, 681127968⟩,
  ⟨10, 704156102⟩,
  ⟨10, 727940843⟩,
  ⟨10, 752504834⟩,
  ⟨10, 777873542⟩,
  ⟨10, 804071046⟩,
  ⟨10, 831124340⟩,
  ⟨10, 859058712⟩,
  ⟨10, 887902872⟩,
  ⟨10, 917683581⟩,
  ⟨10, 948431116⟩,
  ⟨10, 980173821⟩,
  ⟨10, 1012943709⟩,
  ⟨10, 1046770656⟩,
  ⟨10, 1081688571⟩,
  ⟨10, 1117728991⟩,
  ⟨10, 1154927603⟩,
  ⟨10, 1193317802⟩,
  ⟨5, 1236982284⟩,
  ⟨5, 1257332438⟩,
  ⟨5, 1278004743⟩,
  ⟨5, 1299003491⟩,
  ⟨5, 1320335369⟩,
  ⟨5, 1342002742⟩,
  ⟨5, 1364012527⟩,
  ⟨5, 1386367819⟩,
  ⟨5, 1409076307⟩,
  ⟨5, 1432141280⟩,
  ⟨5, 1455568563⟩,
  ⟨5, 1479362859⟩,
  ⟨5, 1503531598⟩,
  ⟨5, 1528077438⟩,
  ⟨5, 1553007931⟩,
  ⟨5, 1578326662⟩,
  ⟨5, 1604042130⟩,
  ⟨5, 1630157888⟩,
  ⟨5, 1656680433⟩,
  ⟨5, 1683614880⟩,
  ⟨5, 1710969558⟩,
  ⟨5, 1738747380⟩,
  ⟨5, 1766956818⟩,
  ⟨5, 1795601508⟩,
  ⟨5, 1824691106⟩,
  ⟨5, 1854229480⟩,
  ⟨5, 1884223637⟩,
  ⟨5, 1914679459⟩,
  ⟨5, 1945606220⟩,
  ⟨5, 1977006709⟩,
  ⟨5, 2008890499⟩,
  ⟨5, 2041261571⟩,
  ⟨5, 2074130576⟩,
  ⟨5, 2107501791⟩,
  ⟨5, 2141382978⟩,
  ⟨5, 2175780446⟩,
  ⟨5, 2210704344⟩,
  ⟨5, 2246157980⟩,
  ⟨5, 2282151624⟩,
  ⟨5, 2318689701⟩,
  ⟨5, 2355784153⟩,
  ⟨5, 2393439377⟩,
  ⟨5, 2431663896⟩,
  ⟨5, 2470464601⟩,
  ⟨5, 2509852818⟩,
  ⟨5, 2549831874⟩,
  ⟨5, 2590413371⟩,
  ⟨5, 2631601837⟩,
  ⟨5, 2673410402⟩]

theorem checkLo00 : tested false 0 10655 816285351120 cellsLo00 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo01 df388e3a588f2cf05720570170491c066ec613b12a0980b8d0087e23c97f3eef
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo01 : List Piece := [
  ⟨5, 2715843794⟩,
  ⟨5, 2758911364⟩,
  ⟨5, 2802620752⟩,
  ⟨5, 2846984345⟩,
  ⟨5, 2892005549⟩,
  ⟨5, 2937697026⟩,
  ⟨5, 2984063698⟩,
  ⟨5, 3031119935⟩,
  ⟨5, 3078870847⟩,
  ⟨5, 3127326785⟩,
  ⟨5, 3176495732⟩,
  ⟨5, 3226391263⟩,
  ⟨5, 3277016992⟩,
  ⟨5, 3328386722⟩,
  ⟨5, 3380505652⟩,
  ⟨5, 3433389829⟩,
  ⟨5, 3487044398⟩,
  ⟨5, 3541480326⟩,
  ⟨5, 3596706434⟩,
  ⟨5, 3652737566⟩,
  ⟨5, 3709577454⟩,
  ⟨5, 3767241147⟩,
  ⟨5, 3825734055⟩,
  ⟨5, 3885073493⟩,
  ⟨5, 3945264877⟩,
  ⟨5, 4006320107⟩,
  ⟨5, 4068248850⟩,
  ⟨5, 4131067194⟩,
  ⟨5, 4194778484⟩,
  ⟨5, 4259399335⟩,
  ⟨5, 4324935110⟩,
  ⟨5, 4391404831⟩,
  ⟨5, 4458814388⟩,
  ⟨5, 4527176152⟩,
  ⟨5, 4596500308⟩,
  ⟨5, 4666804469⟩,
  ⟨5, 4738091820⟩,
  ⟨5, 4810380231⟩,
  ⟨5, 4883675358⟩,
  ⟨5, 4957997721⟩,
  ⟨5, 5033353134⟩,
  ⟨5, 5109755023⟩,
  ⟨5, 5187213916⟩,
  ⟨5, 5265749086⟩,
  ⟨2, 5356340485⟩,
  ⟨3, 5384877730⟩,
  ⟨2, 5437224043⟩,
  ⟨3, 5466146401⟩,
  ⟨2, 5519213734⟩,
  ⟨3, 5548525304⟩,
  ⟨2, 5602334981⟩,
  ⟨3, 5632037349⟩,
  ⟨2, 5686582058⟩,
  ⟨3, 5716687776⟩,
  ⟨2, 5771986111⟩,
  ⟨3, 5802491237⟩,
  ⟨2, 5858546736⟩,
  ⟨3, 5889458451⟩,
  ⟨2, 5946287838⟩,
  ⟨3, 5977610225⟩,
  ⟨2, 6035208450⟩,
  ⟨3, 6066948794⟩,
  ⟨2, 6125335489⟩,
  ⟨3, 6157495248⟩,
  ⟨2, 6216671030⟩,
  ⟨3, 6249254674⟩,
  ⟨2, 6309242600⟩,
  ⟨3, 6342251208⟩,
  ⟨2, 6403042518⟩,
  ⟨3, 6436490332⟩,
  ⟨2, 6498105330⟩,
  ⟨3, 6531987076⟩,
  ⟨2, 6594429896⟩,
  ⟨3, 6628752914⟩,
  ⟨2, 6692041038⟩,
  ⟨3, 6726809819⟩,
  ⟨2, 6790937277⟩,
  ⟨3, 6826159740⟩,
  ⟨2, 6891147264⟩,
  ⟨3, 6926824568⟩,
  ⟨2, 6992672627⟩,
  ⟨3, 7028809260⟩,
  ⟨2, 7095542777⟩,
  ⟨3, 7132139814⟩,
  ⟨2, 7199748652⟩,
  ⟨3, 7236821275⟩,
  ⟨2, 7305327184⟩,
  ⟨3, 7342868899⟩,
  ⟨2, 7412275946⟩,
  ⟨3, 7450295076⟩,
  ⟨2, 7520621972⟩,
  ⟨3, 7559122851⟩,
  ⟨2, 7630361835⟩,
  ⟨3, 7669353039⟩,
  ⟨2, 7741526687⟩,
  ⟨3, 7781009125⟩,
  ⟨2, 7854117381⟩,
  ⟨3, 7894095299⟩,
  ⟨2, 7968165476⟩,
  ⟨3, 8008639393⟩,
  ⟨2, 8083659287⟩,
  ⟨3, 8124645751⟩,
  ⟨2, 8200638779⟩,
  ⟨3, 8242130587⟩,
  ⟨2, 8319100062⟩,
  ⟨3, 8361105491⟩,
  ⟨2, 8439071535⟩,
  ⟨3, 8481595459⟩,
  ⟨2, 8560548943⟩,
  ⟨3, 8603599810⟩,
  ⟨2, 8683565253⟩,
  ⟨3, 8727143267⟩,
  ⟨2, 8808119722⟩,
  ⟨3, 8852229702⟩,
  ⟨2, 8934246220⟩,
  ⟨3, 8978888164⟩,
  ⟨2, 9061930273⟩,
  ⟨3, 9107122185⟩,
  ⟨2, 9191215078⟩,
  ⟨3, 9236948210⟩,
  ⟨2, 9322094948⟩,
  ⟨3, 9368378138⟩,
  ⟨2, 9454600059⟩,
  ⟨3, 9501437382⟩,
  ⟨2, 9588723366⟩,
  ⟨3, 9636124421⟩,
  ⟨2, 9724500860⟩,
  ⟨3, 9772465050⟩,
  ⟨2, 9861929477⟩,
  ⟨3, 9910461716⟩,
  ⟨2, 10001045499⟩,
  ⟨3, 10050145414⟩,
  ⟨2, 10141831467⟩,
  ⟨3, 10191518002⟩,
  ⟨2, 10284333805⟩,
  ⟨3, 10334595959⟩,
  ⟨2, 10428543947⟩,
  ⟨3, 10479391350⟩,
  ⟨2, 10574493851⟩,
  ⟨3, 10625931156⟩,
  ⟨2, 10722174258⟩,
  ⟨3, 10774211009⟩,
  ⟨2, 10871622704⟩,
  ⟨3, 10924257908⟩,
  ⟨2, 11022835014⟩,
  ⟨3, 11076072721⟩,
  ⟨2, 11175849279⟩,
  ⟨3, 11229688096⟩,
  ⟨2, 11330643699⟩,
  ⟨3, 11385104726⟩,
  ⟨2, 11487268080⟩,
  ⟨3, 11542338434⟩,
  ⟨2, 11645711568⟩,
  ⟨3, 11701400994⟩,
  ⟨2, 11806006771⟩,
  ⟨3, 11862319768⟩,
  ⟨2, 11968142326⟩,
  ⟨3, 12025088650⟩,
  ⟨2, 12132157458⟩,
  ⟨3, 12189734690⟩,
  ⟨2, 12298045422⟩,
  ⟨3, 12356257972⟩,
  ⟨2, 12465846542⟩,
  ⟨3, 12524691865⟩,
  ⟨2, 12635534106⟩,
  ⟨3, 12695035157⟩,
  ⟨2, 12807161510⟩,
  ⟨3, 12867303260⟩,
  ⟨2, 12980714625⟩,
  ⟨3, 13041506671⟩,
  ⟨2, 13156227798⟩,
  ⟨3, 13217673792⟩,
  ⟨2, 13333685433⟩,
  ⟨3, 13395795744⟩,
  ⟨2, 13513128965⟩,
  ⟨3, 13575900410⟩,
  ⟨2, 13694548681⟩,
  ⟨3, 13757984964⟩,
  ⟨2, 13877986378⟩,
  ⟨3, 13942084200⟩]

theorem checkLo01 : tested false 10655 11215 3934442632052 cellsLo01 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo02 666e0e12a27cefd93894486434dbc527b67cbb00c706054ae794df86c75ad760
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo02 : List Piece := [
  ⟨2, 14063411164⟩,
  ⟨3, 14128194995⟩,
  ⟨2, 14250879779⟩,
  ⟨3, 14316330972⟩,
  ⟨2, 14440372998⟩,
  ⟨3, 14506502247⟩,
  ⟨2, 14631927092⟩,
  ⟨3, 14698737329⟩,
  ⟨2, 14825522118⟩,
  ⟨3, 14893024448⟩,
  ⟨2, 15021200701⟩,
  ⟨3, 15089391007⟩,
  ⟨2, 15218951522⟩,
  ⟨3, 15287831528⟩,
  ⟨2, 15418816625⟩,
  ⟨3, 15488382400⟩,
  ⟨2, 15620759833⟩,
  ⟨3, 15691036801⟩,
  ⟨2, 15824840213⟩,
  ⟨3, 15895807914⟩,
  ⟨2, 16031035599⟩,
  ⟨3, 16102703954⟩,
  ⟨2, 16239381278⟩,
  ⟨3, 16311754018⟩,
  ⟨2, 16449854146⟩,
  ⟨3, 16522940933⟩,
  ⟨2, 16662498635⟩,
  ⟨3, 16736293206⟩,
  ⟨2, 16877297775⟩,
  ⟨3, 16951802600⟩,
  ⟨2, 17094296337⟩,
  ⟨3, 17169505439⟩,
  ⟨2, 17313451425⟩,
  ⟨3, 17389391973⟩,
  ⟨2, 17534824458⟩,
  ⟨1, 17636506144⟩,
  ⟨2, 17668692295⟩,
  ⟨2, 17758389333⟩,
  ⟨1, 17861125140⟩,
  ⟨2, 17893596462⟩,
  ⟨2, 17984181681⟩,
  ⟨1, 18087959149⟩,
  ⟨2, 18120704934⟩,
  ⟨2, 18212172624⟩,
  ⟨1, 18317014240⟩,
  ⟨2, 18350054368⟩,
  ⟨2, 18442408016⟩,
  ⟨1, 18548319583⟩,
  ⟨2, 18581615190⟩,
  ⟨2, 18674866923⟩,
  ⟨1, 18781852331⟩,
  ⟨2, 18815432647⟩,
  ⟨2, 18909594086⟩,
  ⟨1, 19017640744⟩,
  ⟨2, 19051485185⟩,
  ⟨2, 19146540716⟩,
  ⟨1, 19255671051⟩,
  ⟨2, 19289818763⟩,
  ⟨2, 19385771022⟩,
  ⟨1, 19495979450⟩,
  ⟨2, 19530380915⟩,
  ⟨2, 19627252402⟩,
  ⟨1, 19738553020⟩,
  ⟨2, 19773237621⟩,
  ⟨2, 19871021093⟩,
  ⟨1, 19983399238⟩,
  ⟨2, 20018355405⟩,
  ⟨2, 20117042479⟩,
  ⟨1, 20230521669⟩,
  ⟨2, 20265770138⟩,
  ⟨2, 20365363312⟩,
  ⟨1, 20479947420⟩,
  ⟨2, 20515445883⟩,
  ⟨2, 20615957123⟩,
  ⟨1, 20731650427⟩,
  ⟨2, 20767429392⟩,
  ⟨2, 20868871490⟩,
  ⟨1, 20985656407⟩,
  ⟨2, 21021694450⟩,
  ⟨2, 21124047535⟩,
  ⟨1, 21241948501⟩,
  ⟨2, 21278286021⟩,
  ⟨2, 21381553175⟩,
  ⟨1, 21500562868⟩,
  ⟨2, 21537145966⟩,
  ⟨2, 21641348666⟩,
  ⟨1, 21761481762⟩,
  ⟨2, 21798341427⟩,
  ⟨2, 21903470616⟩,
  ⟨1, 22024708822⟩,
  ⟨2, 22061833105⟩,
  ⟨2, 22167878705⟩,
  ⟨1, 22290245942⟩,
  ⟨2, 22327656252⟩,
  ⟨2, 22434619628⟩,
  ⟨1, 22558118247⟩,
  ⟨2, 22595768457⟩,
  ⟨2, 22703662028⟩,
  ⟨1, 22828295326⟩,
  ⟨2, 22866217006⟩,
  ⟨2, 22975052891⟩,
  ⟨1, 23100801025⟩,
  ⟨2, 23138969530⟩,
  ⟨2, 23248725184⟩,
  ⟨1, 23375612679⟩,
  ⟨2, 23414074386⟩,
  ⟨2, 23524749132⟩,
  ⟨1, 23652768267⟩,
  ⟨2, 23691460568⟩,
  ⟨2, 23803079357⟩,
  ⟨1, 23932242135⟩,
  ⟨2, 23971200785⟩,
  ⟨2, 24083751331⟩,
  ⟨1, 24214035959⟩,
  ⟨2, 24253246234⟩,
  ⟨2, 24366716588⟩,
  ⟨1, 24498148225⟩,
  ⟨2, 24537633601⟩,
  ⟨2, 24652023275⟩,
  ⟨1, 24784604594⟩,
  ⟨2, 24824312324⟩,
  ⟨2, 24939633416⟩,
  ⟨1, 25073365175⟩,
  ⟨2, 25113330638⟩,
  ⟨2, 25229594977⟩,
  ⟨1, 25364453278⟩,
  ⟨2, 25404649460⟩,
  ⟨2, 25521830538⟩,
  ⟨1, 25657842403⟩,
  ⟨2, 25698317431⟩,
  ⟨2, 25816413575⟩,
  ⟨1, 25953566675⟩,
  ⟨2, 25994254587⟩,
  ⟨2, 26113291214⟩,
  ⟨1, 26251597782⟩,
  ⟨2, 26292535253⟩,
  ⟨2, 26412498240⟩,
  ⟨1, 26551932376⟩,
  ⟨2, 26593102870⟩,
  ⟨2, 26713977353⟩,
  ⟨1, 26854566925⟩,
  ⟨2, 26895994360⟩,
  ⟨2, 27017778243⟩,
  ⟨1, 27159522235⟩,
  ⟨2, 27201150728⟩,
  ⟨2, 27323854693⟩,
  ⟨1, 27466754055⟩,
  ⟨2, 27508619977⟩,
  ⟨2, 27632256378⟩,
  ⟨1, 27776283193⟩,
  ⟨2, 27818356871⟩,
  ⟨2, 27942895064⟩,
  ⟨1, 28088075105⟩,
  ⟨2, 28130409991⟩,
  ⟨2, 28255847188⟩,
  ⟨1, 28402166075⟩,
  ⟨2, 28444687714⟩,
  ⟨2, 28571050803⟩,
  ⟨1, 28718521759⟩,
  ⟨2, 28761268661⟩,
  ⟨2, 28888539125⟩,
  ⟨1, 29037132449⟩,
  ⟨2, 29080088286⟩,
  ⟨2, 29208248603⟩,
  ⟨1, 29357991738⟩,
  ⟨2, 29401180499⟩,
  ⟨2, 29530227001⟩,
  ⟨1, 29681117492⟩,
  ⟨2, 29724478552⟩,
  ⟨2, 29854422681⟩,
  ⟨1, 30006458789⟩,
  ⟨2, 30050031683⟩,
  ⟨2, 30180883571⟩,
  ⟨1, 30334033365⟩,
  ⟨2, 30377784885⟩,
  ⟨2, 30509512288⟩,
  ⟨1, 30663803192⟩,
  ⟨2, 30707789181⟩,
  ⟨2, 30840385991⟩,
  ⟨1, 30995799748⟩]

theorem checkLo02 : tested false 11215 11543 7114190177442 cellsLo02 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo03 c1f8f5fcd233d9cc08d70bfd4c68c752fb2961704171b6736f7d2a101a12f5fd
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo03 : List Piece := [
  ⟨2, 31039941657⟩,
  ⟨2, 31173433414⟩,
  ⟨1, 31329985235⟩,
  ⟨2, 31374321994⟩,
  ⟨2, 31508689338⟩,
  ⟨1, 31666342460⟩,
  ⟨2, 31710857290⟩,
  ⟨2, 31846080182⟩,
  ⟨1, 32004862515⟩,
  ⟨2, 32049580189⟩,
  ⟨2, 32185652686⟩,
  ⟨1, 32345560984⟩,
  ⟨2, 32390416648⟩,
  ⟨2, 32527348573⟩,
  ⟨1, 32688379388⟩,
  ⟨2, 32733412222⟩,
  ⟨2, 32871215411⟩,
  ⟨1, 33033331768⟩,
  ⟨2, 33078508100⟩,
  ⟨2, 33217143504⟩,
  ⟨1, 33380374492⟩,
  ⟨2, 33425752416⟩,
  ⟨2, 33565212396⟩,
  ⟨1, 33729537364⟩,
  ⟨2, 33775032395⟩,
  ⟨2, 33915344776⟩,
  ⟨1, 34080774748⟩,
  ⟨2, 34126428398⟩,
  ⟨2, 34267570778⟩,
  ⟨1, 34434065799⟩,
  ⟨2, 34479860134⟩,
  ⟨2, 34621808190⟩,
  ⟨1, 34789398104⟩,
  ⟨2, 34835357498⟩,
  ⟨2, 34978103178⟩,
  ⟨1, 35146783008⟩,
  ⟨2, 35192837769⟩,
  ⟨2, 35336390903⟩,
  ⟨1, 35506154753⟩,
  ⟨2, 35552347361⟩,
  ⟨2, 35696718134⟩,
  ⟨1, 35867525518⟩,
  ⟨2, 35913818676⟩,
  ⟨2, 36058963552⟩,
  ⟨1, 36230842505⟩,
  ⟨2, 36277298013⟩,
  ⟨2, 36423209254⟩,
  ⟨1, 36596134150⟩,
  ⟨2, 36642661835⟩,
  ⟨2, 36789367513⟩,
  ⟨1, 36963352018⟩,
  ⟨2, 37009992281⟩,
  ⟨2, 37157467059⟩,
  ⟨1, 37332465886⟩,
  ⟨2, 37379203406⟩,
  ⟨2, 37527417758⟩,
  ⟨1, 37703459930⟩,
  ⟨2, 37750318569⟩,
  ⟨2, 37899263347⟩,
  ⟨1, 38076343833⟩,
  ⟨2, 38123248377⟩,
  ⟨2, 38272932676⟩,
  ⟨1, 38451042887⟩,
  ⟨2, 38498037722⟩,
  ⟨2, 38648472405⟩,
  ⟨1, 38827564265⟩,
  ⟨2, 38874612324⟩,
  ⟨2, 39025748983⟩,
  ⟨1, 39205853620⟩,
  ⟨2, 39253015991⟩,
  ⟨2, 39404844709⟩,
  ⟨1, 39585934166⟩,
  ⟨2, 39633116196⟩,
  ⟨2, 39785665277⟩,
  ⟨1, 39967750418⟩,
  ⟨2, 40014996054⟩,
  ⟨2, 40168235719⟩,
  ⟨1, 40351267542⟩,
  ⟨2, 40398558264⟩,
  ⟨2, 40552457410⟩,
  ⟨1, 40736467560⟩,
  ⟨2, 40783828647⟩,
  ⟨2, 40938375050⟩,
  ⟨1, 41123352404⟩,
  ⟨2, 41170704168⟩,
  ⟨2, 41325908994⟩,
  ⟨1, 41511843949⟩,
  ⟨1, 41589730314⟩,
  ⟨1, 41667676864⟩,
  ⟨1, 41745716315⟩,
  ⟨1, 41823795006⟩,
  ⟨1, 41901945053⟩,
  ⟨1, 41980134049⟩,
  ⟨1, 42058414319⟩,
  ⟨1, 42136755351⟩,
  ⟨1, 42215144781⟩,
  ⟨1, 42293593172⟩,
  ⟨1, 42372132599⟩,
  ⟨1, 42450709941⟩,
  ⟨1, 42529356086⟩,
  ⟨1, 42608038841⟩,
  ⟨1, 42686812866⟩,
  ⟨1, 42765643302⟩,
  ⟨1, 42844520958⟩,
  ⟨1, 42923455398⟩,
  ⟨1, 43002479640⟩,
  ⟨1, 43081540180⟩,
  ⟨1, 43160666845⟩,
  ⟨1, 43239827079⟩,
  ⟨1, 43319077766⟩,
  ⟨1, 43398382697⟩,
  ⟨1, 43477733002⟩,
  ⟨1, 43557138937⟩,
  ⟨1, 43636631529⟩,
  ⟨1, 43716157719⟩,
  ⟨1, 43795748092⟩,
  ⟨1, 43875371696⟩,
  ⟨1, 43955081934⟩,
  ⟨1, 44034846571⟩,
  ⟨1, 44114652779⟩,
  ⟨1, 44194511903⟩,
  ⟨1, 44274457352⟩,
  ⟨1, 44354433387⟩,
  ⟨1, 44434471230⟩,
  ⟨1, 44514540975⟩,
  ⟨1, 44594695139⟩,
  ⟨1, 44674900822⟩,
  ⟨1, 44755146409⟩,
  ⟨1, 44835442013⟩,
  ⟨1, 44915822969⟩,
  ⟨1, 44996231961⟩,
  ⟨1, 45076702219⟩,
  ⟨1, 45157199337⟩,
  ⟨1, 45237779891⟩,
  ⟨1, 45318409909⟩,
  ⟨1, 45399077248⟩,
  ⟨1, 45479794187⟩,
  ⟨1, 45560592205⟩,
  ⟨1, 45641416546⟩,
  ⟨1, 45722299365⟩,
  ⟨1, 45803207473⟩,
  ⟨1, 45884197427⟩,
  ⟨1, 45965234291⟩,
  ⟨1, 46046306927⟩,
  ⟨1, 46127425173⟩,
  ⟨1, 46208623184⟩,
  ⟨1, 46289845001⟩,
  ⟨1, 46371123828⟩,
  ⟨1, 46452425671⟩,
  ⟨1, 46533806131⟩,
  ⟨1, 46615231293⟩,
  ⟨1, 46696688695⟩,
  ⟨1, 46778190760⟩,
  ⟨1, 46859771065⟩,
  ⟨1, 46941373860⟩,
  ⟨1, 47023028782⟩,
  ⟨1, 47104704390⟩,
  ⟨1, 47186456796⟩,
  ⟨1, 47268252751⟩,
  ⟨1, 47350077417⟩,
  ⟨1, 47431945457⟩,
  ⟨1, 47513889567⟩,
  ⟨1, 47595850655⟩,
  ⟨1, 47677864356⟩,
  ⟨1, 47759895568⟩,
  ⟨1, 47842001923⟩,
  ⟨1, 47924149420⟩,
  ⟨1, 48006322191⟩,
  ⟨1, 48088536231⟩,
  ⟨1, 48170823720⟩,
  ⟨1, 48253127290⟩,
  ⟨1, 48335479561⟩,
  ⟨1, 48417847135⟩,
  ⟨1, 48500287298⟩,
  ⟨1, 48582766225⟩,
  ⟨1, 48665267815⟩,
  ⟨1, 48747808053⟩,
  ⟨1, 48830420270⟩,
  ⟨1, 48913046001⟩,
  ⟨1, 48995718640⟩]

theorem checkLo03 : tested false 11543 11781 9443876817834 cellsLo03 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo04 92e0b4efab2b7967887a928ce19d5370063ae81e6dace8ba001ac56aa7406479
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo04 : List Piece := [
  ⟨1, 49078402135⟩,
  ⟨1, 49161156699⟩,
  ⟨1, 49243946724⟩,
  ⟨1, 49326757892⟩,
  ⟨1, 49409605652⟩,
  ⟨1, 49492522883⟩,
  ⟨1, 49575449309⟩,
  ⟨1, 49658420643⟩,
  ⟨1, 49741401418⟩,
  ⟨1, 49824449807⟩,
  ⟨1, 49907532631⟩,
  ⟨1, 49990632913⟩,
  ⟨1, 50073766252⟩,
  ⟨1, 50156966320⟩,
  ⟨1, 50240175120⟩,
  ⟨1, 50323424068⟩,
  ⟨1, 50406681835⟩,
  ⟨1, 50490003804⟩,
  ⟨1, 50573357375⟩,
  ⟨1, 50656725910⟩,
  ⟨1, 50740124619⟩,
  ⟨1, 50823588931⟩,
  ⟨1, 50907058195⟩,
  ⟨1, 50990565772⟩,
  ⟨1, 51074077409⟩,
  ⟨1, 51157651950⟩,
  ⟨1, 51241255098⟩,
  ⟨1, 51324870854⟩,
  ⟨1, 51408515657⟩,
  ⟨1, 51492222520⟩,
  ⟨1, 51575930598⟩,
  ⟨1, 51659674779⟩,
  ⟨1, 51743419488⟩,
  ⟨1, 51827225930⟩,
  ⟨1, 51911058831⟩,
  ⟨1, 51994900090⟩,
  ⟨1, 52078767014⟩,
  ⟨1, 52162694173⟩,
  ⟨1, 52246620115⟩,
  ⟨1, 52330580020⟩,
  ⟨1, 52414538059⟩,
  ⟨1, 52498553999⟩,
  ⟨1, 52582593968⟩,
  ⟨1, 52666638613⟩,
  ⟨1, 52750707136⟩,
  ⟨1, 52834833597⟩,
  ⟨1, 52918956623⟩,
  ⟨1, 53003107942⟩,
  ⟨1, 53087255551⟩,
  ⟨1, 53171459736⟩,
  ⟨1, 53255684732⟩,
  ⟨1, 53339912982⟩,
  ⟨1, 53424161456⟩,
  ⟨1, 53508463801⟩,
  ⟨1, 53592760300⟩,
  ⟨1, 53677082415⟩,
  ⟨1, 53761398639⟩,
  ⟨1, 53845767177⟩,
  ⟨1, 53930156684⟩,
  ⟨1, 54014542734⟩,
  ⟨1, 54098947896⟩,
  ⟨1, 54183405334⟩,
  ⟨1, 54267851367⟩,
  ⟨1, 54352323188⟩,
  ⟨1, 54436785500⟩,
  ⟨1, 54521296768⟩,
  ⟨1, 54605825009⟩,
  ⟨1, 54690348737⟩,
  ⟨1, 54774887716⟩,
  ⟨1, 54859475550⟩,
  ⟨1, 54944051780⟩,
  ⟨1, 55028649001⟩,
  ⟨1, 55113232787⟩,
  ⟨1, 55197864632⟩,
  ⟨1, 55282509833⟩,
  ⟨1, 55367147144⟩,
  ⟨1, 55451798062⟩,
  ⟨1, 55536494979⟩,
  ⟨1, 55621175558⟩,
  ⟨1, 55705874925⟩,
  ⟨1, 55790557445⟩,
  ⟨1, 55875285433⟩,
  ⟨1, 55960025611⟩,
  ⟨1, 56044754156⟩,
  ⟨1, 56129491924⟩,
  ⟨1, 56214272870⟩,
  ⟨1, 56299036055⟩,
  ⟨1, 56383813803⟩,
  ⟨1, 56468574377⟩,
  ⟨1, 56553375270⟩,
  ⟨1, 56638184378⟩,
  ⟨1, 56722979524⟩,
  ⟨1, 56807781197⟩,
  ⟨1, 56892624360⟩,
  ⟨1, 56977447414⟩,
  ⟨1, 57062280222⟩,
  ⟨1, 57147091583⟩,
  ⟨1, 57231942725⟩,
  ⟨1, 57316798356⟩,
  ⟨1, 57401636416⟩,
  ⟨1, 57486479337⟩,
  ⟨1, 57571359689⟩,
  ⟨1, 57656214982⟩,
  ⟨1, 57741080134⟩,
  ⟨1, 57825919178⟩,
  ⟨1, 57910795962⟩,
  ⟨1, 57995674789⟩,
  ⟨1, 58080531989⟩,
  ⟨1, 58165390098⟩,
  ⟨1, 58250284667⟩,
  ⟨1, 58335150054⟩,
  ⟨1, 58420022149⟩,
  ⟨1, 58504865921⟩,
  ⟨1, 58589743411⟩,
  ⟨1, 58674620357⟩,
  ⟨1, 58759472317⟩,
  ⟨1, 58844322278⟩,
  ⟨1, 58929205802⟩,
  ⟨1, 59014058989⟩,
  ⟨1, 59098913667⟩,
  ⟨1, 59183735979⟩,
  ⟨1, 59268589969⟩,
  ⟨1, 59353440657⟩,
  ⟨1, 59438263571⟩,
  ⟨1, 59523081913⟩,
  ⟨1, 59607929428⟩,
  ⟨1, 59692743402⟩,
  ⟨1, 59777555801⟩,
  ⟨1, 59862334191⟩,
  ⟨1, 59947139911⟩,
  ⟨1, 60031941034⟩,
  ⟨1, 60116708641⟩,
  ⟨1, 60201469344⟩,
  ⟨1, 60286256814⟩,
  ⟨1, 60371008014⟩,
  ⟨1, 60455753759⟩,
  ⟨1, 60540463398⟩,
  ⟨1, 60625197019⟩,
  ⟨1, 60709922197⟩,
  ⟨1, 60794610587⟩,
  ⟨1, 60879289146⟩,
  ⟨1, 60963992509⟩,
  ⟨1, 61048655541⟩,
  ⟨1, 61133310722⟩,
  ⟨1, 61217924520⟩,
  ⟨1, 61302559577⟩,
  ⟨1, 61387184357⟩,
  ⟨1, 61471768744⟩,
  ⟨1, 61556342247⟩,
  ⟨1, 61640934527⟩,
  ⟨1, 61725484227⟩,
  ⟨1, 61810022798⟩,
  ⟨1, 61894516327⟩,
  ⟨1, 61979029982⟩,
  ⟨1, 62063529396⟩,
  ⟨1, 62147984983⟩,
  ⟨1, 62232424949⟩,
  ⟨1, 62316883334⟩,
  ⟨1, 62401294665⟩,
  ⟨1, 62485691757⟩,
  ⟨1, 62570041537⟩,
  ⟨1, 62654407248⟩,
  ⟨1, 62738754773⟩,
  ⟨1, 62823055873⟩,
  ⟨1, 62907338448⟩,
  ⟨1, 62991636418⟩,
  ⟨1, 63075886103⟩,
  ⟨1, 63160116168⟩,
  ⟨1, 63244295163⟩,
  ⟨1, 63328488376⟩,
  ⟨1, 63412659867⟩,
  ⟨1, 63496781117⟩,
  ⟨1, 63580883387⟩,
  ⟨1, 63664995518⟩,
  ⟨1, 63749054141⟩,
  ⟨1, 63833092973⟩,
  ⟨1, 63917076279⟩,
  ⟨1, 64001071019⟩,
  ⟨1, 64085042208⟩,
  ⟨1, 64168960178⟩]

theorem checkLo04 : tested false 11781 11961 10188963368963 cellsLo04 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo05 6714fcc80798025af7a45e38e1e406a039245ebadafbc02da492652bdf0be575
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo05 : List Piece := [
  ⟨1, 64252852319⟩,
  ⟨1, 64336754530⟩,
  ⟨1, 64420598838⟩,
  ⟨1, 64504420005⟩,
  ⟨1, 64588184616⟩,
  ⟨1, 64671955545⟩,
  ⟨1, 64755698857⟩,
  ⟨1, 64839385026⟩,
  ⟨1, 64923045055⟩,
  ⟨1, 65006710543⟩,
  ⟨1, 65090316919⟩,
  ⟨1, 65173894824⟩,
  ⟨1, 65257412266⟩,
  ⟨1, 65340933065⟩,
  ⟨1, 65424426044⟩,
  ⟨1, 65507856522⟩,
  ⟨1, 65591258769⟩,
  ⟨1, 65674662619⟩,
  ⟨1, 65758003306⟩,
  ⟨1, 65841312742⟩,
  ⟨1, 65924558785⟩,
  ⟨1, 66007804875⟩,
  ⟨1, 66091021274⟩,
  ⟨1, 66174170387⟩,
  ⟨1, 66257287255⟩,
  ⟨1, 66340403753⟩,
  ⟨1, 66423455124⟩,
  ⟨1, 66506470615⟩,
  ⟨1, 66589420382⟩,
  ⟨1, 66672367395⟩,
  ⟨1, 66755279917⟩,
  ⟨1, 66838121999⟩,
  ⟨1, 66920930465⟩,
  ⟨1, 67003734155⟩,
  ⟨1, 67086469663⟩,
  ⟨1, 67169166849⟩,
  ⟨1, 67251793023⟩,
  ⟨1, 67334414324⟩,
  ⟨1, 67416998291⟩,
  ⟨1, 67499509347⟩,
  ⟨1, 67581982664⟩,
  ⟨1, 67664450264⟩,
  ⟨1, 67746843301⟩,
  ⟨1, 67829195828⟩,
  ⟨1, 67911475264⟩,
  ⟨1, 67993744488⟩,
  ⟨1, 68075976803⟩,
  ⟨1, 68158130378⟩,
  ⟨1, 68240243281⟩,
  ⟨1, 68322345465⟩,
  ⟨1, 68404372965⟩,
  ⟨1, 68486355996⟩,
  ⟨1, 68568263071⟩,
  ⟨1, 68650157162⟩,
  ⟨1, 68732008164⟩,
  ⟨1, 68813780021⟩,
  ⟨1, 68895506296⟩,
  ⟨1, 68977220776⟩,
  ⟨1, 69058857565⟩,
  ⟨1, 69140444905⟩,
  ⟨1, 69221952563⟩,
  ⟨1, 69303446278⟩,
  ⟨1, 69384894471⟩,
  ⟨1, 69466256943⟩,
  ⟨1, 69547574443⟩,
  ⟨1, 69628875151⟩,
  ⟨1, 69710093553⟩,
  ⟨1, 69791260758⟩,
  ⟨1, 69872345220⟩,
  ⟨1, 69953412214⟩,
  ⟨1, 70034431354⟩,
  ⟨1, 70115362359⟩,
  ⟨1, 70196243082⟩,
  ⟨1, 70277104953⟩,
  ⟨1, 70357882404⟩,
  ⟨1, 70438604155⟩,
  ⟨1, 70519241066⟩,
  ⟨1, 70599856414⟩,
  ⟨1, 70680420150⟩,
  ⟨1, 70760893032⟩,
  ⟨1, 70841313877⟩,
  ⟨1, 70921712834⟩,
  ⟨1, 71002024440⟩,
  ⟨1, 71082275646⟩,
  ⟨1, 71162438178⟩,
  ⟨1, 71242578201⟩,
  ⟨1, 71322662718⟩,
  ⟨1, 71402653793⟩,
  ⟨1, 71482588998⟩,
  ⟨1, 71562499456⟩,
  ⟨1, 71642317186⟩,
  ⟨1, 71722074563⟩,
  ⟨1, 71801738916⟩,
  ⟨1, 71881379273⟩,
  ⟨1, 71960961063⟩,
  ⟨1, 72040443666⟩,
  ⟨1, 72119868415⟩,
  ⟨1, 72199265593⟩,
  ⟨1, 72278567021⟩,
  ⟨1, 72357806981⟩,
  ⟨1, 72436948893⟩,
  ⟨1, 72516061973⟩,
  ⟨1, 72595115464⟩,
  ⟨1, 72674066302⟩,
  ⟨1, 72752956432⟩,
  ⟨1, 72831817158⟩,
  ⟨1, 72910578974⟩,
  ⟨1, 72989273927⟩,
  ⟨1, 73067868763⟩,
  ⟨1, 73146431866⟩,
  ⟨1, 73224932658⟩,
  ⟨1, 73303329335⟩,
  ⟨1, 73381660475⟩,
  ⟨1, 73459958517⟩,
  ⟨1, 73538156731⟩,
  ⟨1, 73616282239⟩,
  ⟨1, 73694307239⟩,
  ⟨1, 73772297300⟩,
  ⟨1, 73850221587⟩,
  ⟨1, 73928036668⟩,
  ⟨1, 74005786137⟩,
  ⟨1, 74083498000⟩,
  ⟨1, 74161107320⟩,
  ⟨1, 74238643011⟩,
  ⟨1, 74316072843⟩,
  ⟨1, 74393465243⟩,
  ⟨1, 74470788836⟩,
  ⟨1, 74547999919⟩,
  ⟨1, 74625142789⟩,
  ⟨1, 74702245969⟩,
  ⟨1, 74779242822⟩,
  ⟨1, 74856161882⟩,
  ⟨1, 74932973174⟩,
  ⟨1, 75009743865⟩,
  ⟨1, 75086443793⟩,
  ⟨1, 75163029469⟩,
  ⟨1, 75239540981⟩,
  ⟨1, 75316011180⟩,
  ⟨1, 75392372014⟩,
  ⟨1, 75468652072⟩,
  ⟨1, 75544821228⟩,
  ⟨1, 75620948382⟩,
  ⟨1, 75697001679⟩,
  ⟨1, 75772935376⟩,
  ⟨1, 75848795048⟩,
  ⟨1, 75924608859⟩,
  ⟨1, 76000310935⟩,
  ⟨1, 76075929514⟩,
  ⟨1, 76151433692⟩,
  ⟨1, 76226893101⟩,
  ⟨1, 76302275875⟩,
  ⟨1, 76377534656⟩,
  ⟨1, 76452718754⟩,
  ⟨1, 76527854536⟩,
  ⟨1, 76602874841⟩,
  ⟨1, 76677808584⟩,
  ⟨1, 76752625096⟩,
  ⟨1, 76827393565⟩,
  ⟨1, 76902083793⟩,
  ⟨1, 76976648073⟩,
  ⟨1, 77051132295⟩,
  ⟨1, 77125566344⟩,
  ⟨1, 77199882010⟩,
  ⟨1, 77274107843⟩,
  ⟨1, 77348215756⟩,
  ⟨1, 77422271556⟩,
  ⟨1, 77496247327⟩,
  ⟨1, 77570090400⟩,
  ⟨1, 77643854688⟩,
  ⟨1, 77717564733⟩,
  ⟨1, 77791153750⟩,
  ⟨1, 77864650849⟩,
  ⟨1, 77938026808⟩,
  ⟨1, 78011346292⟩,
  ⟨1, 78084585120⟩,
  ⟨1, 78157688447⟩,
  ⟨1, 78230709498⟩,
  ⟨1, 78303674778⟩,
  ⟨1, 78376515163⟩,
  ⟨1, 78449261205⟩]

theorem checkLo05 : tested false 11961 12141 12873161000595 cellsLo05 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo06 5b0230668b5518312fb086a17f225d188c17fd6660f0f41208d7bdad2a92b53c
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo06 : List Piece := [
  ⟨1, 78521882830⟩,
  ⟨1, 78594445341⟩,
  ⟨1, 78666924758⟩,
  ⟨1, 78739266615⟩,
  ⟨1, 78811523433⟩,
  ⟨1, 78883720105⟩,
  ⟨1, 78955791743⟩,
  ⟨1, 79027763505⟩,
  ⟨1, 79099610817⟩,
  ⟨1, 79171396453⟩,
  ⟨1, 79243095197⟩,
  ⟨1, 79314652296⟩,
  ⟨1, 79386124354⟩,
  ⟨1, 79457532226⟩,
  ⟨1, 79528813355⟩,
  ⟨1, 79599993346⟩,
  ⟨1, 79671042730⟩,
  ⟨1, 79742029467⟩,
  ⟨1, 79812926846⟩,
  ⟨1, 79883680917⟩,
  ⟨1, 79954344551⟩,
  ⟨1, 80024945479⟩,
  ⟨1, 80095414394⟩,
  ⟨1, 80165778500⟩,
  ⟨1, 80236012128⟩,
  ⟨1, 80306178955⟩,
  ⟨1, 80376255423⟩,
  ⟨1, 80446184511⟩,
  ⟨1, 80516022258⟩,
  ⟨1, 80585792648⟩,
  ⟨1, 80655429365⟩,
  ⟨1, 80724958466⟩,
  ⟨1, 80794356120⟩,
  ⟨1, 80863682987⟩,
  ⟨1, 80932918345⟩,
  ⟨1, 81002002736⟩,
  ⟨1, 81070993017⟩,
  ⟨1, 81139912625⟩,
  ⟨1, 81208699434⟩,
  ⟨1, 81277374283⟩,
  ⟨1, 81345913421⟩,
  ⟨1, 81414381507⟩,
  ⟨1, 81482754141⟩,
  ⟨1, 81550974876⟩,
  ⟨1, 81619100263⟩,
  ⟨1, 81687151960⟩,
  ⟨1, 81755066253⟩,
  ⟨1, 81822866993⟩,
  ⟨1, 81890529537⟩,
  ⟨1, 81958120478⟩,
  ⟨1, 82025613154⟩,
  ⟨1, 82092948703⟩,
  ⟨1, 82160186889⟩,
  ⟨1, 82227351851⟩,
  ⟨1, 82294376375⟩,
  ⟨1, 82361283827⟩,
  ⟨1, 82428053625⟩,
  ⟨1, 82494745404⟩,
  ⟨1, 82561337546⟩,
  ⟨1, 82627772147⟩,
  ⟨1, 82694107135⟩,
  ⟨1, 82760363777⟩,
  ⟨1, 82826481557⟩,
  ⟨1, 82892477445⟩,
  ⟨1, 82958333673⟩,
  ⟨1, 83024109297⟩,
  ⟨1, 83089784867⟩,
  ⟨1, 83155298892⟩,
  ⟨1, 83220710982⟩,
  ⟨1, 83286044318⟩,
  ⟨1, 83351234275⟩,
  ⟨1, 83416301967⟩,
  ⟨1, 83481224266⟩,
  ⟨1, 83546067153⟩,
  ⟨1, 83610809407⟩,
  ⟨1, 83675383983⟩,
  ⟨1, 83739856660⟩,
  ⟨1, 83804247071⟩,
  ⟨1, 83868492387⟩,
  ⟨1, 83932612923⟩,
  ⟨1, 83996588782⟩,
  ⟨1, 84060480588⟩,
  ⟨1, 84124268261⟩,
  ⟨1, 84187887117⟩,
  ⟨1, 84251402927⟩,
  ⟨1, 84314833646⟩,
  ⟨1, 84378118628⟩,
  ⟨1, 84441274941⟩,
  ⟨1, 84504285267⟩,
  ⟨1, 84567208924⟩,
  ⟨1, 84630026828⟩,
  ⟨1, 84692673402⟩,
  ⟨1, 84755216861⟩,
  ⟨1, 84817671310⟩,
  ⟨1, 84879977557⟩,
  ⟨1, 84942153353⟩,
  ⟨1, 85004181427⟩,
  ⟨1, 85066120863⟩,
  ⟨1, 85127954888⟩,
  ⟨1, 85189613515⟩,
  ⟨1, 85251164852⟩,
  ⟨1, 85312627460⟩,
  ⟨1, 85373940078⟩,
  ⟨1, 85435121017⟩,
  ⟨1, 85496151341⟩,
  ⟨1, 85557091702⟩,
  ⟨1, 85617921506⟩,
  ⟨1, 85678577082⟩,
  ⟨1, 85739121245⟩,
  ⟨1, 85799577144⟩,
  ⟨1, 85859881219⟩,
  ⟨1, 85920050638⟩,
  ⟨1, 85980064711⟩,
  ⟨1, 86039989985⟩,
  ⟨1, 86099803929⟩,
  ⟨1, 86159439938⟩,
  ⟨1, 86218965514⟩,
  ⟨1, 86278398397⟩,
  ⟨1, 86337675384⟩,
  ⟨1, 86396819193⟩,
  ⟨1, 86455806234⟩,
  ⟨1, 86514700830⟩,
  ⟨1, 86573482865⟩,
  ⟨1, 86632086171⟩,
  ⟨1, 86690575779⟩,
  ⟨1, 86748970368⟩,
  ⟨1, 86807209907⟩,
  ⟨1, 86865310781⟩,
  ⟨1, 86923256476⟩,
  ⟨1, 86981105840⟩,
  ⟨1, 87038843875⟩,
  ⟨1, 87096396867⟩,
  ⟨1, 87153836898⟩,
  ⟨1, 87211180658⟩,
  ⟨1, 87268369341⟩,
  ⟨1, 87325415347⟩,
  ⟨1, 87382304818⟩,
  ⟨1, 87439095649⟩,
  ⟨1, 87495772635⟩,
  ⟨1, 87552265110⟩,
  ⟨1, 87608643199⟩,
  ⟨1, 87664922839⟩,
  ⟨1, 87721042953⟩,
  ⟨1, 87777023343⟩,
  ⟨1, 87832841280⟩,
  ⟨1, 87888562486⟩,
  ⟨1, 87944168779⟩,
  ⟨1, 87999585515⟩,
  ⟨1, 88054887356⟩,
  ⟨1, 88110090006⟩,
  ⟨1, 88165130340⟩,
  ⟨1, 88220028216⟩,
  ⟨1, 88274767011⟩,
  ⟨1, 88329403960⟩,
  ⟨1, 88383922461⟩,
  ⟨1, 88438253272⟩,
  ⟨1, 88492466676⟩,
  ⟨1, 88546579520⟩,
  ⟨1, 88600530715⟩,
  ⟨1, 88654335394⟩,
  ⟨1, 88707978119⟩,
  ⟨1, 88761519016⟩,
  ⟨1, 88814942665⟩,
  ⟨1, 88868173831⟩,
  ⟨1, 88921288546⟩,
  ⟨1, 88974298963⟩,
  ⟨1, 89027146940⟩,
  ⟨1, 89079846282⟩,
  ⟨1, 89132384471⟩,
  ⟨1, 89184817569⟩,
  ⟨1, 89237133335⟩,
  ⟨1, 89289253922⟩,
  ⟨1, 89341256490⟩,
  ⟨1, 89393155568⟩,
  ⟨1, 89444889449⟩,
  ⟨1, 89496472783⟩,
  ⟨1, 89547895196⟩,
  ⟨1, 89599209666⟩,
  ⟨1, 89650404855⟩,
  ⟨1, 89701406386⟩]

theorem checkLo06 : tested false 12141 12321 15198144910786 cellsLo06 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo07 d2bb9d356b770d22b576721926f0cf3266b64911cfa80eea8717cf6668058893
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo07 : List Piece := [
  ⟨1, 89752285905⟩,
  ⟨1, 89803063015⟩,
  ⟨1, 89853672804⟩,
  ⟨1, 89904132071⟩,
  ⟨1, 89954425384⟩,
  ⟨1, 90004611399⟩,
  ⟨1, 90054678354⟩,
  ⟨1, 90104546774⟩,
  ⟨1, 90154296885⟩,
  ⟨1, 90203938862⟩,
  ⟨1, 90253413135⟩,
  ⟨1, 90302736862⟩,
  ⟨1, 90351892808⟩,
  ⟨1, 90400941962⟩,
  ⟨1, 90449869137⟩,
  ⟨1, 90498597770⟩,
  ⟨1, 90547205570⟩,
  ⟨1, 90595704406⟩,
  ⟨1, 90644036550⟩,
  ⟨1, 90692213971⟩,
  ⟨1, 90740225961⟩,
  ⟨1, 90788126430⟩,
  ⟨1, 90835906030⟩,
  ⟨1, 90883484880⟩,
  ⟨1, 90930941597⟩,
  ⟨1, 90978288760⟩,
  ⟨1, 91025468985⟩,
  ⟨1, 91072492254⟩,
  ⟨1, 91119347764⟩,
  ⟨1, 91166093761⟩,
  ⟨1, 91212716957⟩,
  ⟨1, 91259137451⟩,
  ⟨1, 91305436146⟩,
  ⟨1, 91351623079⟩,
  ⟨1, 91397642619⟩,
  ⟨1, 91443504069⟩,
  ⟨1, 91489196052⟩,
  ⟨1, 91534778750⟩,
  ⟨1, 91580236934⟩,
  ⟨1, 91625492631⟩,
  ⟨1, 91670624825⟩,
  ⟨1, 91715645357⟩,
  ⟨1, 91760495024⟩,
  ⟨1, 91805187861⟩,
  ⟨1, 91849710566⟩,
  ⟨1, 91894121267⟩,
  ⟨1, 91938407358⟩,
  ⟨1, 91982488933⟩,
  ⟨1, 92026447441⟩,
  ⟨1, 92070291858⟩,
  ⟨1, 92113968442⟩,
  ⟨1, 92157484450⟩,
  ⟨1, 92200828643⟩,
  ⟨1, 92244060926⟩,
  ⟨1, 92287169723⟩,
  ⟨1, 92330070840⟩,
  ⟨1, 92372850031⟩,
  ⟨1, 92415512245⟩,
  ⟨1, 92458005748⟩,
  ⟨1, 92500338774⟩,
  ⟨1, 92542501103⟩,
  ⟨1, 92584548828⟩,
  ⟨1, 92626473101⟩,
  ⟨1, 92668188914⟩,
  ⟨1, 92709779461⟩,
  ⟨1, 92751255968⟩,
  ⟨1, 92792561469⟩,
  ⟨1, 92833706720⟩,
  ⟨1, 92874680669⟩,
  ⟨1, 92915537902⟩,
  ⟨1, 92956270761⟩,
  ⟨1, 92996794359⟩,
  ⟨1, 93037194558⟩,
  ⟨1, 93077478455⟩,
  ⟨1, 93117591432⟩,
  ⟨1, 93157540813⟩,
  ⟨1, 93197320227⟩,
  ⟨1, 93236981691⟩,
  ⟨1, 93276520291⟩,
  ⟨1, 93315848545⟩,
  ⟨1, 93355051947⟩,
  ⟨1, 93394138634⟩,
  ⟨1, 93433052904⟩,
  ⟨1, 93471804642⟩,
  ⟨1, 93510383122⟩,
  ⟨1, 93548846379⟩,
  ⟨1, 93587184397⟩,
  ⟨1, 93625312212⟩,
  ⟨1, 93663314519⟩,
  ⟨1, 93701198435⟩,
  ⟨1, 93738911021⟩,
  ⟨1, 93776459890⟩,
  ⟨1, 93813837693⟩,
  ⟨1, 93851095401⟩,
  ⟨1, 93888229736⟩,
  ⟨1, 93925151938⟩,
  ⟨1, 93961949782⟩,
  ⟨1, 93998629288⟩,
  ⟨1, 94035135429⟩,
  ⟨1, 94071477872⟩,
  ⟨1, 94107647767⟩,
  ⟨1, 94143699546⟩,
  ⟨1, 94179626651⟩,
  ⟨1, 94215340582⟩,
  ⟨1, 94250930486⟩,
  ⟨1, 94286401089⟩,
  ⟨1, 94321700235⟩,
  ⟨1, 94356831924⟩,
  ⟨1, 94391793964⟩,
  ⟨1, 94426635304⟩,
  ⟨1, 94461353030⟩,
  ⟨1, 94495856081⟩,
  ⟨1, 94530234115⟩,
  ⟨1, 94564495135⟩,
  ⟨1, 94598581874⟩,
  ⟨1, 94632503655⟩,
  ⟨1, 94666253679⟩,
  ⟨1, 94699882451⟩,
  ⟨1, 94733386821⟩,
  ⟨1, 94766678154⟩,
  ⟨1, 94799843287⟩,
  ⟨1, 94832888986⟩,
  ⟨1, 94865765354⟩,
  ⟨1, 94898471439⟩,
  ⟨1, 94931007153⟩,
  ⟨1, 94963423244⟩,
  ⟨1, 94995713509⟩,
  ⟨1, 95027789881⟩,
  ⟨1, 95059741396⟩,
  ⟨1, 95091573757⟩,
  ⟨1, 95123234065⟩,
  ⟨1, 95154724750⟩,
  ⟨1, 95186045504⟩,
  ⟨1, 95217246198⟩,
  ⟨1, 95248323461⟩,
  ⟨1, 95279182369⟩,
  ⟨1, 95309918902⟩,
  ⟨1, 95340535342⟩,
  ⟨1, 95370979617⟩,
  ⟨1, 95401256360⟩,
  ⟨1, 95431361578⟩,
  ⟨1, 95461346046⟩,
  ⟨1, 95491205877⟩,
  ⟨1, 95520850652⟩,
  ⟨1, 95550371197⟩,
  ⟨1, 95579770987⟩,
  ⟨1, 95609000520⟩,
  ⟨1, 95638060276⟩,
  ⟨1, 95666948824⟩,
  ⟨1, 95695716366⟩,
  ⟨1, 95724361221⟩,
  ⟨1, 95752789873⟩,
  ⟨1, 95781096567⟩,
  ⟨1, 95809280043⟩,
  ⟨1, 95837292615⟩,
  ⟨1, 95865138235⟩,
  ⟨1, 95892810402⟩,
  ⟨1, 95920362369⟩,
  ⟨1, 95947791953⟩,
  ⟨1, 95975005467⟩,
  ⟨1, 96002093761⟩,
  ⟨1, 96029063656⟩,
  ⟨1, 96055861318⟩,
  ⟨1, 96082491186⟩,
  ⟨1, 96108949212⟩,
  ⟨1, 96135287601⟩,
  ⟨1, 96161501985⟩,
  ⟨1, 96187500056⟩,
  ⟨1, 96213376142⟩,
  ⟨1, 96239129514⟩,
  ⟨1, 96264715278⟩,
  ⟨1, 96290131168⟩,
  ⟨1, 96315374732⟩,
  ⟨1, 96340499205⟩,
  ⟨1, 96365501854⟩,
  ⟨1, 96390286794⟩,
  ⟨1, 96414949143⟩,
  ⟨1, 96439491658⟩,
  ⟨1, 96463863551⟩,
  ⟨1, 96488066772⟩]

theorem checkLo07 : tested false 12321 12501 16833146248325 cellsLo07 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo08 ab7dcdde98f2458b24ef0acae1f015a7a8c51c3cbd03111177a2fe10efba0317
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo08 : List Piece := [
  ⟨1, 96512100503⟩,
  ⟨1, 96536012995⟩,
  ⟨1, 96559804849⟩,
  ⟨1, 96583378545⟩,
  ⟨1, 96606830756⟩,
  ⟨1, 96630162795⟩,
  ⟨1, 96653324961⟩,
  ⟨1, 96676317492⟩,
  ⟨1, 96699141897⟩,
  ⟨1, 96721846106⟩,
  ⟨1, 96744428562⟩,
  ⟨1, 96766794498⟩,
  ⟨1, 96789038804⟩,
  ⟨1, 96811162218⟩,
  ⟨1, 96833117867⟩,
  ⟨1, 96854903438⟩,
  ⟨1, 96876521444⟩,
  ⟨1, 96898017667⟩,
  ⟨1, 96919393875⟩,
  ⟨1, 96940554570⟩,
  ⟨1, 96961594200⟩,
  ⟨1, 96982514503⟩,
  ⟨1, 97003264560⟩,
  ⟨1, 97023847564⟩,
  ⟨1, 97044260833⟩,
  ⟨1, 97064554612⟩,
  ⟨1, 97084729496⟩,
  ⟨1, 97104686853⟩,
  ⟨1, 97124524643⟩,
  ⟨1, 97144243042⟩,
  ⟨1, 97163792813⟩,
  ⟨1, 97183174769⟩,
  ⟨1, 97202390701⟩,
  ⟨1, 97221484818⟩,
  ⟨1, 97240460064⟩,
  ⟨1, 97259219147⟩,
  ⟨1, 97277859964⟩,
  ⟨1, 97296381557⟩,
  ⟨1, 97314736713⟩,
  ⟨1, 97332922566⟩,
  ⟨1, 97350940000⟩,
  ⟨1, 97368839296⟩,
  ⟨1, 97386621206⟩,
  ⟨1, 97404185858⟩,
  ⟨1, 97421634435⟩,
  ⟨1, 97438962157⟩,
  ⟨1, 97456125820⟩,
  ⟨1, 97473119439⟩,
  ⟨1, 97489949389⟩,
  ⟨1, 97506658017⟩,
  ⟨1, 97523251167⟩,
  ⟨1, 97539626338⟩,
  ⟨1, 97555884873⟩,
  ⟨1, 97572024901⟩,
  ⟨1, 97587999565⟩,
  ⟨1, 97603808564⟩,
  ⟨1, 97619451325⟩,
  ⟨1, 97634976282⟩,
  ⟨1, 97650383847⟩,
  ⟨1, 97665574530⟩,
  ⟨1, 97680652176⟩,
  ⟨1, 97695608561⟩,
  ⟨1, 97710402426⟩,
  ⟨1, 97725029043⟩,
  ⟨1, 97739491157⟩,
  ⟨1, 97753835774⟩,
  ⟨1, 97768064454⟩,
  ⟨1, 97782078099⟩,
  ⟨1, 97795978506⟩,
  ⟨1, 97809758594⟩,
  ⟨1, 97823376453⟩,
  ⟨1, 97836826154⟩,
  ⟨1, 97850114480⟩,
  ⟨1, 97863285698⟩,
  ⟨1, 97876343610⟩,
  ⟨1, 97889182838⟩,
  ⟨1, 97901910922⟩,
  ⟨1, 97914521427⟩,
  ⟨1, 97926970169⟩,
  ⟨1, 97939251184⟩,
  ⟨1, 97951372190⟩,
  ⟨1, 97963374790⟩,
  ⟨1, 97975265193⟩,
  ⟨1, 97986939590⟩,
  ⟨1, 97998502632⟩,
  ⟨1, 98009948545⟩,
  ⟨1, 98021234528⟩,
  ⟨1, 98032353594⟩,
  ⟨1, 98043312918⟩,
  ⟨1, 98054154677⟩,
  ⟨1, 98064885265⟩,
  ⟨1, 98075401187⟩,
  ⟨1, 98085806399⟩,
  ⟨1, 98096094732⟩,
  ⟨1, 98106223692⟩,
  ⟨1, 98116188174⟩,
  ⟨1, 98125992031⟩,
  ⟨1, 98135678956⟩,
  ⟨1, 98145259513⟩,
  ⟨1, 98154622441⟩,
  ⟨1, 98163876859⟩,
  ⟨1, 98173016214⟩,
  ⟨1, 98181995900⟩,
  ⟨1, 98190812266⟩,
  ⟨1, 98199469221⟩,
  ⟨1, 98208012012⟩,
  ⟨1, 98216444132⟩,
  ⟨1, 98224664430⟩,
  ⟨1, 98232774675⟩,
  ⟨1, 98240772259⟩,
  ⟨1, 98248611114⟩,
  ⟨1, 98256286367⟩,
  ⟨1, 98263805174⟩,
  ⟨1, 98271208903⟩,
  ⟨1, 98278504378⟩,
  ⟨1, 98285587098⟩,
  ⟨1, 98292564633⟩,
  ⟨1, 98299427023⟩,
  ⟨1, 98306133072⟩,
  ⟨1, 98312675773⟩,
  ⟨1, 98319062859⟩,
  ⟨1, 98325336526⟩,
  ⟨1, 98331504598⟩,
  ⟨1, 98337459685⟩,
  ⟨1, 98343308526⟩,
  ⟨1, 98349044796⟩,
  ⟨1, 98354626172⟩,
  ⟨1, 98360045263⟩,
  ⟨1, 98365310309⟩,
  ⟨1, 98370461365⟩,
  ⟨1, 98375508490⟩,
  ⟨1, 98380344949⟩,
  ⟨1, 98385076085⟩,
  ⟨1, 98389694447⟩,
  ⟨1, 98394159893⟩,
  ⟨1, 98398462956⟩,
  ⟨1, 98402615328⟩,
  ⟨1, 98406653475⟩,
  ⟨1, 98410588271⟩,
  ⟨1, 98414314144⟩,
  ⟨1, 98417936273⟩,
  ⟨1, 98421445919⟩,
  ⟨1, 98424805346⟩,
  ⟨1, 98428001655⟩,
  ⟨1, 98431048646⟩,
  ⟨1, 98433983071⟩,
  ⟨1, 98436817767⟩,
  ⟨1, 98439440049⟩,
  ⟨1, 98441962693⟩,
  ⟨1, 98444372895⟩,
  ⟨1, 98446634466⟩,
  ⟨1, 98448736518⟩,
  ⟨1, 98450685878⟩,
  ⟨1, 98452526714⟩,
  ⟨1, 98454268798⟩,
  ⟨1, 98455798902⟩,
  ⟨1, 98457230990⟩,
  ⟨1, 98458553506⟩,
  ⟨1, 98459726499⟩,
  ⟨1, 98460740572⟩,
  ⟨1, 98461604345⟩,
  ⟨1, 98462360052⟩,
  ⟨1, 98463017530⟩,
  ⟨1, 98463467835⟩,
  ⟨1, 98463818609⟩,
  ⟨1, 98464060908⟩,
  ⟨1, 98464155476⟩,
  ⟨1, 98464092136⟩,
  ⟨1, 98463881334⟩,
  ⟨1, 98463563157⟩,
  ⟨1, 98463147361⟩,
  ⟨1, 98462525297⟩,
  ⟨1, 98461805980⟩,
  ⟨1, 98460978103⟩,
  ⟨1, 98460004613⟩,
  ⟨1, 98458874341⟩,
  ⟨1, 98457599986⟩,
  ⟨1, 98456216398⟩,
  ⟨1, 98454737359⟩,
  ⟨1, 98453053621⟩]

theorem checkLo08 : tested false 12501 12681 17615666708279 cellsLo08 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo09 8d92003157e13bd65caa41929b665877ed1900a870a00045647dc2a3928cda46
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo09 : List Piece := [
  ⟨1, 98451272803⟩,
  ⟨1, 98449386823⟩,
  ⟨1, 98447356894⟩,
  ⟨1, 98445169572⟩,
  ⟨1, 98442839647⟩,
  ⟨1, 98440401948⟩,
  ⟨1, 98437870308⟩,
  ⟨1, 98435135938⟩,
  ⟨1, 98432307342⟩,
  ⟨1, 98429372274⟩,
  ⟨1, 98426295263⟩,
  ⟨1, 98423061574⟩,
  ⟨1, 98419687308⟩,
  ⟨1, 98416208508⟩,
  ⟨1, 98412635226⟩,
  ⟨1, 98408859344⟩,
  ⟨1, 98404991737⟩,
  ⟨1, 98401019580⟩,
  ⟨1, 98396905240⟩,
  ⟨1, 98392638240⟩,
  ⟨1, 98388230605⟩,
  ⟨1, 98383718664⟩,
  ⟨1, 98379116107⟩,
  ⟨1, 98374310816⟩,
  ⟨1, 98369415317⟩,
  ⟨1, 98364417106⟩,
  ⟨1, 98359278389⟩,
  ⟨1, 98353987921⟩,
  ⟨1, 98348557382⟩,
  ⟨1, 98343024592⟩,
  ⟨1, 98337402646⟩,
  ⟨1, 98331579742⟩,
  ⟨1, 98325667368⟩,
  ⟨1, 98319652680⟩,
  ⟨1, 98313502418⟩,
  ⟨1, 98307198509⟩,
  ⟨1, 98300758118⟩,
  ⟨1, 98294216068⟩,
  ⟨1, 98287587305⟩,
  ⟨1, 98280756912⟩,
  ⟨1, 98273839655⟩,
  ⟨1, 98266822860⟩,
  ⟨1, 98259668405⟩,
  ⟨1, 98252365898⟩,
  ⟨1, 98244925627⟩,
  ⟨1, 98237387766⟩,
  ⟨1, 98229761234⟩,
  ⟨1, 98221937297⟩,
  ⟨1, 98214026426⟩,
  ⟨1, 98206017901⟩,
  ⟨1, 98197873022⟩,
  ⟨1, 98189580917⟩,
  ⟨1, 98181152952⟩,
  ⟨1, 98172628303⟩,
  ⟨1, 98164018715⟩,
  ⟨1, 98155212012⟩,
  ⟨1, 98146319991⟩,
  ⟨1, 98137330200⟩,
  ⟨1, 98128208470⟩,
  ⟨1, 98118938916⟩,
  ⟨1, 98109535756⟩,
  ⟨1, 98100036414⟩,
  ⟨1, 98090455090⟩,
  ⟨1, 98080676818⟩,
  ⟨1, 98070816623⟩,
  ⟨1, 98060859107⟩,
  ⟨1, 98050770582⟩,
  ⟨1, 98040536498⟩,
  ⟨1, 98030171141⟩,
  ⟨1, 98019709650⟩,
  ⟨1, 98009167383⟩,
  ⟨1, 97998430505⟩,
  ⟨1, 97987613047⟩,
  ⟨1, 97976701819⟩,
  ⟨1, 97965659141⟩,
  ⟨1, 97954471839⟩,
  ⟨1, 97943155306⟩,
  ⟨1, 97931745657⟩,
  ⟨1, 97920255241⟩,
  ⟨1, 97908573214⟩,
  ⟨1, 97896810556⟩,
  ⟨1, 97884955222⟩,
  ⟨1, 97872971080⟩,
  ⟨1, 97860844614⟩,
  ⟨1, 97848590133⟩,
  ⟨1, 97836243044⟩,
  ⟨1, 97823817393⟩,
  ⟨1, 97811199256⟩,
  ⟨1, 97798506626⟩,
  ⟨1, 97785718476⟩,
  ⟨1, 97772806678⟩,
  ⟨1, 97759753053⟩,
  ⟨1, 97746572299⟩,
  ⟨1, 97733300556⟩,
  ⟨1, 97719953224⟩,
  ⟨1, 97706413391⟩,
  ⟨1, 97692801232⟩,
  ⟨1, 97679096828⟩,
  ⟨1, 97665268340⟩,
  ⟨1, 97651297671⟩,
  ⟨1, 97637204936⟩,
  ⟨1, 97623021296⟩,
  ⟨1, 97608764399⟩,
  ⟨1, 97594317969⟩,
  ⟨1, 97579797784⟩,
  ⟨1, 97565188068⟩,
  ⟨1, 97550455807⟩,
  ⟨1, 97535583913⟩,
  ⟨1, 97520591783⟩,
  ⟨1, 97505508696⟩,
  ⟨1, 97490354207⟩,
  ⟨1, 97475011780⟩,
  ⟨1, 97459598058⟩,
  ⟨1, 97444094904⟩,
  ⟨1, 97428473496⟩,
  ⟨1, 97412714010⟩,
  ⟨1, 97396833607⟩,
  ⟨1, 97380864597⟩,
  ⟨1, 97364825707⟩,
  ⟨1, 97348601916⟩,
  ⟨1, 97332307805⟩,
  ⟨1, 97315924896⟩,
  ⟨1, 97299425581⟩,
  ⟨1, 97282788894⟩,
  ⟨1, 97266035196⟩,
  ⟨1, 97249193192⟩,
  ⟨1, 97232283270⟩,
  ⟨2, 97137318562⟩,
  ⟨2, 97102935923⟩,
  ⟨1, 97145915466⟩,
  ⟨2, 97050451506⟩,
  ⟨2, 97014963915⟩,
  ⟨1, 97056866272⟩,
  ⟨2, 96960987734⟩,
  ⟨2, 96924405081⟩,
  ⟨1, 96965190141⟩,
  ⟨2, 96868777952⟩,
  ⟨2, 96831206481⟩,
  ⟨1, 96870931557⟩,
  ⟨2, 96774024991⟩,
  ⟨2, 96735426773⟩,
  ⟨1, 96774002550⟩,
  ⟨2, 96676673430⟩,
  ⟨2, 96637011815⟩,
  ⟨1, 96674543865⟩,
  ⟨2, 96576781253⟩,
  ⟨2, 96536065436⟩,
  ⟨1, 96572561675⟩,
  ⟨2, 96474297088⟩,
  ⟨2, 96432586305⟩,
  ⟨1, 96468055370⟩,
  ⟨2, 96369321936⟩,
  ⟨2, 96326675236⟩,
  ⟨1, 96361030196⟩,
  ⟨2, 96261856428⟩,
  ⟨2, 96218189119⟩,
  ⟨1, 96251532418⟩,
  ⟨2, 96152003505⟩,
  ⟨2, 96107323237⟩,
  ⟨1, 96139616608⟩,
  ⟨2, 96039615040⟩,
  ⟨2, 95994029905⟩,
  ⟨1, 96025331911⟩,
  ⟨2, 95924889708⟩,
  ⟨2, 95878361865⟩,
  ⟨1, 95908582504⟩,
  ⟨2, 95807778584⟩,
  ⟨2, 95760270245⟩,
  ⟨1, 95789515988⟩,
  ⟨2, 95688334907⟩,
  ⟨2, 95639859247⟩,
  ⟨1, 95668136042⟩,
  ⟨2, 95566512383⟩,
  ⟨2, 95517125476⟩,
  ⟨1, 95544443152⟩,
  ⟨2, 95442409259⟩,
  ⟨2, 95392169530⟩,
  ⟨1, 95418442765⟩,
  ⟨2, 95316027297⟩,
  ⟨2, 95264849735⟩]

theorem checkLo09 : tested false 12681 12897 21014407569325 cellsLo09 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo10 f0b197496747e543cf14c4930211dd3d256118601d8f9e463e5e050011f8b440
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo10 : List Piece := [
  ⟨1, 95290182749⟩,
  ⟨2, 95187466749⟩,
  ⟨2, 95135363559⟩,
  ⟨1, 95159713862⟩,
  ⟨2, 95056583688⟩,
  ⟨2, 95003660126⟩,
  ⟨1, 95027086308⟩,
  ⟨2, 94923575000⟩,
  ⟨2, 94869793009⟩,
  ⟨1, 94892208006⟩,
  ⟨2, 94788392723⟩,
  ⟨2, 94733717088⟩,
  ⟨1, 94755225133⟩,
  ⟨2, 94651088883⟩,
  ⟨2, 94595527994⟩,
  ⟨1, 94616138842⟩,
  ⟨2, 94511618602⟩,
  ⟨2, 94455231415⟩,
  ⟨1, 94474952055⟩,
  ⟨2, 94370077733⟩,
  ⟨2, 94312923079⟩,
  ⟨1, 94331669373⟩,
  ⟨2, 94226471458⟩,
  ⟨2, 94168462634⟩,
  ⟨1, 94186336936⟩,
  ⟨2, 94080893889⟩,
  ⟨2, 94022044516⟩,
  ⟨1, 94039007916⟩,
  ⟨2, 93933207574⟩,
  ⟨2, 93873620895⟩,
  ⟨1, 93889730250⟩,
  ⟨2, 93783604965⟩,
  ⟨2, 93723243586⟩,
  ⟨1, 93738412545⟩,
  ⟨2, 93632038905⟩,
  ⟨2, 93570867088⟩,
  ⟨1, 93585200667⟩,
  ⟨2, 93478561213⟩,
  ⟨2, 93416589692⟩,
  ⟨1, 93430092899⟩,
  ⟨2, 93323127927⟩,
  ⟨2, 93260412321⟩,
  ⟨1, 93273096986⟩,
  ⟨2, 93165831031⟩,
  ⟨2, 93102431511⟩,
  ⟨1, 93114210304⟩,
  ⟨2, 93006678158⟩,
  ⟨2, 92942509401⟩,
  ⟨1, 92953485143⟩,
  ⟨2, 92845760533⟩,
  ⟨2, 92780832839⟩,
  ⟨1, 92790970371⟩,
  ⟨2, 92682944789⟩,
  ⟨2, 92617363079⟩,
  ⟨1, 92626713772⟩,
  ⟨2, 92518415809⟩,
  ⟨2, 92452142278⟩,
  ⟨1, 92460624810⟩,
  ⟨2, 92352134513⟩,
  ⟨2, 92285132299⟩,
  ⟨1, 92292848230⟩,
  ⟨2, 92184142531⟩,
  ⟨2, 92116424915⟩,
  ⟨1, 92123380188⟩,
  ⟨2, 92014402398⟩,
  ⟨2, 91946023749⟩,
  ⟨1, 91952228578⟩,
  ⟨2, 91843003843⟩,
  ⟨2, 91774019559⟩,
  ⟨1, 91779389908⟩,
  ⟨2, 91669953089⟩,
  ⟨2, 91600281252⟩,
  ⟨1, 91604919666⟩,
  ⟨2, 91495339061⟩,
  ⟨2, 91424990351⟩,
  ⟨1, 91428857243⟩,
  ⟨2, 91319031313⟩,
  ⟨2, 91248106733⟩,
  ⟨1, 91251257252⟩,
  ⟨2, 91141210708⟩,
  ⟨2, 91069676511⟩,
  ⟨1, 91072026912⟩,
  ⟨2, 90961836852⟩,
  ⟨2, 90889656584⟩,
  ⟨1, 90891307890⟩,
  ⟨2, 90780954584⟩,
  ⟨2, 90708136499⟩,
  ⟨1, 90709096232⟩,
  ⟨2, 90598523172⟩,
  ⟨2, 90525121737⟩,
  ⟨1, 90525399937⟩,
  ⟨2, 90414630199⟩,
  ⟨2, 90340701630⟩,
  ⟨1, 90340214121⟩,
  ⟨2, 90229281971⟩,
  ⟨2, 90154746452⟩,
  ⟨1, 90153592470⟩,
  ⟨2, 90042566001⟩,
  ⟨2, 89967433937⟩,
  ⟨1, 89965577816⟩,
  ⟨2, 89854355154⟩,
  ⟨2, 89778724712⟩,
  ⟨1, 89776217268⟩,
  ⟨2, 89664823626⟩,
  ⟨2, 89588658912⟩,
  ⟨1, 89585420227⟩,
  ⟨2, 89473933151⟩,
  ⟨2, 89397198132⟩,
  ⟨1, 89393325694⟩,
  ⟨2, 89281723279⟩,
  ⟨2, 89204429367⟩,
  ⟨1, 89199931645⟩,
  ⟨2, 89088158891⟩,
  ⟨2, 89010359326⟩,
  ⟨1, 89005243973⟩,
  ⟨2, 88893321915⟩,
  ⟨2, 88815070143⟩,
  ⟨1, 88809256320⟩,
  ⟨2, 88697220470⟩,
  ⟨2, 88618437830⟩,
  ⟨1, 88612022544⟩,
  ⟨2, 88499937318⟩,
  ⟨2, 88420631314⟩,
  ⟨1, 88413580716⟩,
  ⟨2, 88301347330⟩,
  ⟨2, 88221616424⟩,
  ⟨1, 88213979946⟩,
  ⟨2, 88101621725⟩,
  ⟨2, 88021430760⟩,
  ⟨1, 88013127977⟩,
  ⟨2, 87900722343⟩,
  ⟨2, 87820035262⟩,
  ⟨1, 87811162779⟩,
  ⟨2, 87698686354⟩,
  ⟨2, 87617514137⟩,
  ⟨1, 87608080014⟩,
  ⟨2, 87495479523⟩,
  ⟨2, 87413873528⟩,
  ⟨1, 87403886547⟩,
  ⟨2, 87291181933⟩,
  ⟨2, 87209193430⟩,
  ⟨1, 87198572588⟩,
  ⟨2, 87085798345⟩,
  ⟨2, 87003351409⟩,
  ⟨1, 86992191687⟩,
  ⟨2, 86879411257⟩,
  ⟨2, 86796514334⟩,
  ⟨1, 86784778672⟩,
  ⟨2, 86671896891⟩,
  ⟨2, 86588644895⟩,
  ⟨1, 86576385171⟩,
  ⟨2, 86463420225⟩,
  ⟨2, 86379778376⟩,
  ⟨1, 86366917026⟩,
  ⟨2, 86253946930⟩,
  ⟨2, 86169879319⟩,
  ⟨1, 86156510919⟩,
  ⟨2, 86043512726⟩,
  ⟨2, 85959027959⟩,
  ⟨1, 85945157211⟩,
  ⟨2, 85832077744⟩,
  ⟨2, 85747229762⟩,
  ⟨1, 85732865365⟩,
  ⟨2, 85619723516⟩,
  ⟨2, 85534561245⟩,
  ⟨1, 85519623605⟩,
  ⟨2, 85406454351⟩,
  ⟨2, 85320901809⟩,
  ⟨1, 85305485366⟩,
  ⟨2, 85192348840⟩,
  ⟨2, 85106413352⟩,
  ⟨1, 85090483320⟩,
  ⟨2, 84977285783⟩,
  ⟨2, 84891060336⟩,
  ⟨1, 84874664229⟩,
  ⟨2, 84761426526⟩,
  ⟨2, 84674876289⟩,
  ⟨1, 84657938652⟩,
  ⟨2, 84544734319⟩,
  ⟨2, 84457824822⟩]

theorem checkLo10 : tested false 12897 13197 27083856616493 cellsLo10 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo11 0536d0419eb330338fc0048e3792916e58e2ae3a7218a899d4d630a9646c9e12
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo11 : List Piece := [
  ⟨1, 84440438624⟩,
  ⟨2, 84327243615⟩,
  ⟨2, 84239982987⟩,
  ⟨1, 84222151054⟩,
  ⟨2, 84108916451⟩,
  ⟨2, 84021356667⟩,
  ⟨1, 84003088256⟩,
  ⟨2, 83889829800⟩,
  ⟨2, 83802017642⟩,
  ⟨1, 83783236257⟩,
  ⟨2, 83669988833⟩,
  ⟨2, 83581850533⟩,
  ⟨1, 83562646432⟩,
  ⟨2, 83449468263⟩,
  ⟨2, 83361012286⟩,
  ⟨1, 83341349019⟩,
  ⟨2, 83228150096⟩,
  ⟨2, 83139463234⟩,
  ⟨1, 83119391760⟩,
  ⟨2, 83006187724⟩,
  ⟨2, 82917239338⟩,
  ⟨1, 82896681771⟩,
  ⟨2, 82783548140⟩,
  ⟨2, 82694302991⟩,
  ⟨1, 82673349436⟩,
  ⟨2, 82560260306⟩,
  ⟨2, 82470726588⟩,
  ⟨1, 82449383864⟩,
  ⟨2, 82336291244⟩,
  ⟨2, 82246516751⟩,
  ⟨1, 82224790897⟩,
  ⟨2, 82111711366⟩,
  ⟨2, 82021745508⟩,
  ⟨1, 81999560804⟩,
  ⟨2, 81886528855⟩,
  ⟨2, 81796293999⟩,
  ⟨1, 81773739594⟩,
  ⟨2, 81660809356⟩,
  ⟨2, 81570315117⟩,
  ⟨1, 81547357337⟩,
  ⟨2, 81434440161⟩,
  ⟨2, 81343774661⟩,
  ⟨1, 81320458611⟩,
  ⟨2, 81207571662⟩,
  ⟨2, 81116700401⟩,
  ⟨1, 81092952410⟩,
  ⟨2, 80980168942⟩,
  ⟨2, 80889058615⟩,
  ⟨1, 80864966191⟩,
  ⟨2, 80752260190⟩,
  ⟨2, 80660918232⟩,
  ⟨1, 80636488228⟩,
  ⟨2, 80523812161⟩,
  ⟨2, 80432284937⟩,
  ⟨1, 80407521459⟩,
  ⟨2, 80294891360⟩,
  ⟨2, 80203226436⟩,
  ⟨1, 80178055788⟩,
  ⟨2, 80065504251⟩,
  ⟨2, 79973626482⟩,
  ⟨1, 79948136498⟩,
  ⟨2, 79835718358⟩,
  ⟨2, 79743636190⟩,
  ⟨1, 79717790416⟩,
  ⟨2, 79605419087⟩,
  ⟨2, 79513217122⟩,
  ⟨1, 79487063946⟩,
  ⟨2, 79374752452⟩,
  ⟨2, 79282398787⟩,
  ⟨1, 79255862802⟩,
  ⟨2, 79143685891⟩,
  ⟨2, 79051145850⟩,
  ⟨1, 79024313172⟩,
  ⟨2, 78912242026⟩,
  ⟨2, 78819522412⟩,
  ⟨1, 78792398367⟩,
  ⟨2, 78680389898⟩,
  ⟨2, 78587536114⟩,
  ⟨1, 78560127444⟩,
  ⟨2, 78448192173⟩,
  ⟨2, 78355251375⟩,
  ⟨1, 78327483940⟩,
  ⟨2, 78215657541⟩,
  ⟨2, 78122556028⟩,
  ⟨1, 78094512725⟩,
  ⟨2, 77982846059⟩,
  ⟨2, 77889590325⟩,
  ⟨1, 77861240373⟩,
  ⟨2, 77749650244⟩,
  ⟨2, 77656322392⟩,
  ⟨1, 77627708976⟩,
  ⟨2, 77516207170⟩,
  ⟨2, 77422776822⟩,
  ⟨1, 77393827130⟩,
  ⟨2, 77282485726⟩,
  ⟨2, 77188917836⟩,
  ⟨1, 77159715438⟩,
  ⟨2, 77048507912⟩,
  ⟨2, 76954808676⟩,
  ⟨1, 76925358781⟩,
  ⟨2, 76814241217⟩,
  ⟨2, 76720456852⟩,
  ⟨1, 76690764504⟩,
  ⟨2, 76579746783⟩,
  ⟨2, 76485919289⟩,
  ⟨1, 76455914263⟩,
  ⟨2, 76345032968⟩,
  ⟨2, 76251091131⟩,
  ⟨1, 76220852979⟩,
  ⟨2, 76110154845⟩,
  ⟨2, 76016105792⟩,
  ⟨1, 75985602351⟩,
  ⟨2, 75875007665⟩,
  ⟨2, 75780930220⟩,
  ⟨1, 75750206349⟩,
  ⟨2, 75639725255⟩,
  ⟨2, 75545588250⟩,
  ⟨1, 75514572500⟩,
  ⟨2, 75404274391⟩,
  ⟨2, 75310046479⟩,
  ⟨1, 75278817358⟩,
  ⟨2, 75168678870⟩,
  ⟨2, 75074363690⟩,
  ⟨1, 75042927642⟩,
  ⟨2, 74932903141⟩,
  ⟨2, 74838545309⟩,
  ⟨1, 74806906939⟩,
  ⟨2, 74697007685⟩,
  ⟨2, 74602648635⟩,
  ⟨1, 74570737426⟩,
  ⟨2, 74460996253⟩,
  ⟨2, 74366565311⟩,
  ⟨1, 74334462776⟩,
  ⟨2, 74224927299⟩,
  ⟨2, 74130429921⟩,
  ⟨1, 74098101759⟩,
  ⟨2, 73988691979⟩,
  ⟨2, 73894209371⟩,
  ⟨1, 73861696267⟩,
  ⟨2, 73752423694⟩,
  ⟨2, 73657921432⟩,
  ⟨1, 73625156331⟩,
  ⟨2, 73516090469⟩,
  ⟨2, 73421536574⟩,
  ⟨1, 73388597095⟩,
  ⟨2, 73279708411⟩,
  ⟨2, 73185108070⟩,
  ⟨1, 73151998504⟩,
  ⟨2, 73043247754⟩,
  ⟨2, 72948642165⟩,
  ⟨1, 72915366829⟩,
  ⟨2, 72806762959⟩,
  ⟨2, 72712194349⟩,
  ⟨1, 72678684503⟩,
  ⟨2, 72570259176⟩,
  ⟨2, 72475658129⟩,
  ⟨1, 72441992313⟩,
  ⟨2, 72333791419⟩,
  ⟨2, 72239162165⟩,
  ⟨1, 72205307194⟩,
  ⟨2, 72097254167⟩,
  ⟨2, 72002674034⟩,
  ⟨1, 71968670556⟩,
  ⟨2, 71860773916⟩,
  ⟨2, 71766211072⟩,
  ⟨1, 71731992275⟩,
  ⟨2, 71624318714⟩,
  ⟨2, 71529742119⟩,
  ⟨1, 71495381699⟩,
  ⟨2, 71387906435⟩,
  ⟨2, 71293320559⟩,
  ⟨1, 71258824055⟩,
  ⟨2, 71151505253⟩,
  ⟨2, 71056949691⟩,
  ⟨1, 71022320899⟩,
  ⟨2, 70915168538⟩,
  ⟨2, 70820681170⟩,
  ⟨1, 70785853584⟩,
  ⟨2, 70678899470⟩,
  ⟨2, 70584415676⟩]

theorem checkLo11 : tested false 13197 13497 23272222950406 cellsLo11 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo12 1d9923a44ecc0af587ec1d7242dcce36692417e56a134b50d92740a7e0efe058
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo12 : List Piece := [
  ⟨1, 70549462610⟩,
  ⟨2, 70442748157⟩,
  ⟨2, 70348271102⟩,
  ⟨1, 70313163500⟩,
  ⟨2, 70206614770⟩,
  ⟨2, 70112219961⟩,
  ⟨1, 70076994807⟩,
  ⟨2, 69970621198⟩,
  ⟨2, 69876276122⟩,
  ⟨1, 69840868296⟩,
  ⟨2, 69734735699⟩,
  ⟨2, 69640409104⟩,
  ⟨1, 69604892194⟩,
  ⟨2, 69498971945⟩,
  ⟨2, 69404668054⟩,
  ⟨1, 69369046667⟩,
  ⟨2, 69263300535⟩,
  ⟨2, 69169059177⟩,
  ⟨1, 69133334934⟩,
  ⟨2, 69027772158⟩,
  ⟨2, 68933629205⟩,
  ⟨3, 68781229874⟩,
  ⟨2, 68698280807⟩,
  ⟨3, 68546183981⟩,
  ⟨2, 68463128436⟩,
  ⟨3, 68311236831⟩,
  ⟨2, 68228145336⟩,
  ⟨3, 68076495117⟩,
  ⟨2, 67993343310⟩,
  ⟨3, 67841938281⟩,
  ⟨2, 67758690220⟩,
  ⟨3, 67607569244⟩,
  ⟨2, 67524237330⟩,
  ⟨3, 67373368267⟩,
  ⟨2, 67289985623⟩,
  ⟨3, 67139371860⟩,
  ⟨2, 67055981826⟩,
  ⟨3, 66905594204⟩,
  ⟨2, 66822129405⟩,
  ⟨3, 66672071525⟩,
  ⟨2, 66588542856⟩,
  ⟨3, 66438716291⟩,
  ⟨2, 66355188663⟩,
  ⟨3, 66205631667⟩,
  ⟨2, 66122081891⟩,
  ⟨3, 65972796048⟩,
  ⟨2, 65889191934⟩,
  ⟨3, 65740213090⟩,
  ⟨2, 65656563336⟩,
  ⟨3, 65507861138⟩,
  ⟨2, 65424199381⟩,
  ⟨3, 65275779124⟩,
  ⟨2, 65192145163⟩,
  ⟨3, 65043973807⟩,
  ⟨2, 64960304297⟩,
  ⟨3, 64812484901⟩,
  ⟨2, 64728787057⟩,
  ⟨3, 64581223585⟩,
  ⟨2, 64497562722⟩,
  ⟨3, 64350290688⟩,
  ⟨2, 64266643011⟩,
  ⟨3, 64119664506⟩,
  ⟨2, 64035998255⟩,
  ⟨3, 63889348708⟩,
  ⟨2, 63805671389⟩,
  ⟨3, 63659319827⟩,
  ⟨2, 63575664609⟩,
  ⟨3, 63429613733⟩,
  ⟨2, 63346019709⟩,
  ⟨3, 63200241243⟩,
  ⟨2, 63116644064⟩,
  ⟨3, 62971235267⟩,
  ⟨2, 62887643889⟩,
  ⟨3, 62742511236⟩,
  ⟨2, 62658988821⟩,
  ⟨3, 62514167636⟩,
  ⟨2, 62430687455⟩,
  ⟨3, 62286180107⟩,
  ⟨2, 62202713414⟩,
  ⟨3, 62058552148⟩,
  ⟨2, 61975105517⟩,
  ⟨3, 61831260701⟩,
  ⟨2, 61747866697⟩,
  ⟨3, 61604341944⟩,
  ⟨2, 61521035782⟩,
  ⟨3, 61377801874⟩,
  ⟨2, 61294523966⟩,
  ⟨3, 61151674093⟩,
  ⟨2, 61068431676⟩,
  ⟨3, 60925876993⟩,
  ⟨2, 60842728926⟩,
  ⟨3, 60700501326⟩,
  ⟨2, 60617424740⟩,
  ⟨3, 60475527088⟩,
  ⟨2, 60392492320⟩,
  ⟨3, 60250955227⟩,
  ⟨2, 60167969067⟩,
  ⟨3, 60026764322⟩,
  ⟨2, 59943856096⟩,
  ⟨3, 59802985793⟩,
  ⟨2, 59720191843⟩,
  ⟨3, 59579628047⟩,
  ⟨2, 59496888145⟩,
  ⟨3, 59356721774⟩,
  ⟨2, 59274041791⟩,
  ⟨3, 59134185944⟩,
  ⟨2, 59051625541⟩,
  ⟨3, 58912111860⟩,
  ⟨2, 58829647278⟩,
  ⟨3, 58690475039⟩,
  ⟨2, 58608076758⟩,
  ⟨3, 58469277647⟩,
  ⟨2, 58386953065⟩,
  ⟨3, 58248499386⟩,
  ⟨2, 58166275122⟩,
  ⟨3, 58028168776⟩,
  ⟨2, 57946080529⟩,
  ⟨3, 57808293184⟩,
  ⟨2, 57726283099⟩,
  ⟨3, 57588904023⟩,
  ⟨2, 57506977896⟩,
  ⟨3, 57369919983⟩,
  ⟨2, 57288134437⟩,
  ⟨3, 57151429260⟩,
  ⟨2, 57069759995⟩,
  ⟨3, 56933409023⟩,
  ⟨2, 56851827417⟩,
  ⟨3, 56715859728⟩,
  ⟨2, 56634372419⟩,
  ⟨3, 56498761831⟩,
  ⟨2, 56417396139⟩,
  ⟨3, 56282141577⟩,
  ⟨2, 56200930940⟩,
  ⟨3, 56066005943⟩,
  ⟨2, 55984893971⟩,
  ⟨3, 55850384390⟩,
  ⟨2, 55769375525⟩,
  ⟨3, 55635198545⟩,
  ⟨2, 55554348675⟩,
  ⟨3, 55420532700⟩,
  ⟨2, 55339818632⟩,
  ⟨3, 55206365501⟩,
  ⟨2, 55125758680⟩,
  ⟨3, 54992696677⟩,
  ⟨2, 54912201776⟩,
  ⟨3, 54779503343⟩,
  ⟨2, 54699148011⟩,
  ⟨3, 54566815228⟩,
  ⟨2, 54486630769⟩,
  ⟨3, 54354637224⟩,
  ⟨2, 54274568535⟩,
  ⟨3, 54142995643⟩,
  ⟨2, 54063049022⟩,
  ⟨3, 53931815412⟩,
  ⟨2, 53852042427⟩,
  ⟨3, 53721178640⟩,
  ⟨2, 53641556597⟩,
  ⟨3, 53511060806⟩,
  ⟨2, 53431563499⟩,
  ⟨3, 53301464922⟩,
  ⟨2, 53222095623⟩,
  ⟨3, 53092366839⟩,
  ⟨2, 53013152695⟩,
  ⟨3, 52883795592⟩,
  ⟨2, 52804765664⟩,
  ⟨3, 52675753531⟩,
  ⟨2, 52596855769⟩,
  ⟨3, 52468268547⟩,
  ⟨2, 52389505994⟩,
  ⟨3, 52261265564⟩,
  ⟨2, 52182690752⟩,
  ⟨3, 52054823329⟩,
  ⟨2, 51976413879⟩,
  ⟨3, 51848920712⟩,
  ⟨2, 51770649439⟩,
  ⟨3, 51643555966⟩,
  ⟨2, 51565427390⟩,
  ⟨3, 51438709059⟩,
  ⟨2, 51360747201⟩,
  ⟨3, 51234403916⟩]

theorem checkLo12 : tested false 13497 13930 26244983576470 cellsLo12 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo13 398147b48acc84d7fb5f45f2c705280c73faecce9fd86164905a48ae9ae9d2e8
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo13 : List Piece := [
  ⟨2, 51156639216⟩,
  ⟨3, 51030646610⟩,
  ⟨2, 50953026464⟩,
  ⟨3, 50827461351⟩,
  ⟨2, 50749989150⟩,
  ⟨3, 50624773981⟩,
  ⟨2, 50547500568⟩,
  ⟨3, 50422662750⟩,
  ⟨2, 50345566053⟩,
  ⟨3, 50221105260⟩,
  ⟨2, 50144158917⟩,
  ⟨3, 50020101346⟩,
  ⟨2, 49943308581⟩,
  ⟨3, 49819628217⟩,
  ⟨2, 49743014327⟩,
  ⟨3, 49619711539⟩,
  ⟨2, 49543304101⟩,
  ⟨3, 49420355244⟩,
  ⟨2, 49344102733⟩,
  ⟨3, 49221581623⟩,
  ⟨2, 49145489449⟩,
  ⟨3, 49023321632⟩,
  ⟨2, 48947436567⟩,
  ⟨3, 48825647998⟩,
  ⟨2, 48749949181⟩,
  ⟨3, 48628539807⟩,
  ⟨2, 48553001613⟩,
  ⟨3, 48431995034⟩,
  ⟨2, 48356620241⟩,
  ⟨3, 48235992987⟩,
  ⟨2, 48160806687⟩,
  ⟨3, 48040558243⟩,
  ⟨2, 47965584919⟩,
  ⟨3, 47845692256⟩,
  ⟨2, 47770884906⟩,
  ⟨3, 47651419757⟩,
  ⟨2, 47576780098⟩,
  ⟨3, 47457670203⟩,
  ⟨2, 47383245980⟩,
  ⟨3, 47264514979⟩,
  ⟨2, 47190284174⟩,
  ⟨3, 47071932171⟩,
  ⟨2, 46997871210⟩,
  ⟨3, 46879922011⟩,
  ⟨2, 46806032691⟩,
  ⟨3, 46688463736⟩,
  ⟨2, 46614769834⟩,
  ⟨3, 46497579117⟩,
  ⟨2, 46424104818⟩,
  ⟨3, 46307270277⟩,
  ⟨2, 46233969525⟩,
  ⟨3, 46117560470⟩,
  ⟨2, 46044434834⟩,
  ⟨3, 45928381060⟩,
  ⟨2, 45855476387⟩,
  ⟨3, 45739801609⟩,
  ⟨2, 45667098018⟩,
  ⟨3, 45551801577⟩,
  ⟨2, 45479273607⟩,
  ⟨3, 45364378321⟩,
  ⟨2, 45292028667⟩,
  ⟨3, 45177512109⟩,
  ⟨2, 45105363147⟩,
  ⟨3, 44991224699⟩,
  ⟨2, 44919300992⟩,
  ⟨3, 44805517434⟩,
  ⟨2, 44733773341⟩,
  ⟨3, 44620412267⟩,
  ⟨2, 44548849355⟩,
  ⟨3, 44435843754⟩,
  ⟨2, 44364506244⟩,
  ⟨3, 44251877463⟩,
  ⟨2, 44180744550⟩,
  ⟨3, 44068492079⟩,
  ⟨2, 43997541917⟩,
  ⟨3, 43885687868⟩,
  ⟨2, 43814921147⟩,
  ⟨3, 43703444220⟩,
  ⟨2, 43632883411⟩,
  ⟨3, 43521781759⟩,
  ⟨2, 43451448861⟩,
  ⟨3, 43340701022⟩,
  ⟨2, 43270553221⟩,
  ⟨3, 43160223316⟩,
  ⟨2, 43090261200⟩,
  ⟨3, 42980285575⟩,
  ⟨2, 42910551860⟩,
  ⟨3, 42800951058⟩,
  ⟨2, 42731425617⟩,
  ⟨3, 42622198254⟩,
  ⟨2, 42552859761⟩,
  ⟨3, 42444027051⟩,
  ⟨2, 42374876434⟩,
  ⟨3, 42266417527⟩,
  ⟨2, 42197475499⟩,
  ⟨3, 42089389768⟩,
  ⟨2, 42020678538⟩,
  ⟨3, 41912944482⟩,
  ⟨2, 41844421086⟩,
  ⟨3, 41737100599⟩,
  ⟨2, 41668767272⟩,
  ⟨3, 41561796853⟩,
  ⟨2, 41493694403⟩,
  ⟨3, 41387095565⟩,
  ⟨2, 41319203723⟩,
  ⟨3, 41212976155⟩,
  ⟨2, 41145273848⟩,
  ⟨3, 41039437236⟩,
  ⟨2, 40971926255⟩,
  ⟨3, 40866457942⟩,
  ⟨2, 40799158453⟩,
  ⟨3, 40694059569⟩,
  ⟨2, 40626991832⟩,
  ⟨3, 40522241539⟩,
  ⟨2, 40455364364⟩,
  ⟨3, 40351022805⟩,
  ⟨2, 40284338287⟩,
  ⟨3, 40180343961⟩,
  ⟨2, 40113891170⟩,
  ⟨3, 40010264120⟩,
  ⟨2, 39944023628⟩,
  ⟨3, 39840763302⟩,
  ⟨2, 39774714689⟩,
  ⟨3, 39671839377⟩,
  ⟨2, 39605984047⟩,
  ⟨3, 39503474588⟩,
  ⟨2, 39437831489⟩,
  ⟨3, 39335687414⟩,
  ⟨2, 39270277032⟩,
  ⟨3, 39168476209⟩,
  ⟨2, 39103258949⟩,
  ⟨3, 39001861306⟩,
  ⟨2, 38936837625⟩,
  ⟨3, 38835783070⟩,
  ⟨2, 38770991243⟩,
  ⟨3, 38670299600⟩,
  ⟨2, 38605720965⟩,
  ⟨3, 38505391095⟩,
  ⟨2, 38441006149⟩,
  ⟨3, 38341056134⟩,
  ⟨2, 38276865152⟩,
  ⟨3, 38177275784⟩,
  ⟨2, 38113297603⟩,
  ⟨3, 38014067760⟩,
  ⟨2, 37950322021⟩,
  ⟨3, 37851432630⟩,
  ⟨2, 37787880153⟩,
  ⟨3, 37689387504⟩,
  ⟨2, 37626029922⟩,
  ⟨3, 37527875510⟩,
  ⟨2, 37464749435⟩,
  ⟨3, 37366952397⟩,
  ⟨2, 37304039621⟩,
  ⟨3, 37206598777⟩,
  ⟨2, 37143880237⟩,
  ⟨3, 37046813603⟩,
  ⟨2, 36984289315⟩,
  ⟨3, 36887577918⟩,
  ⟨2, 36825266650⟩,
  ⟨3, 36728909649⟩,
  ⟨2, 36666829213⟩,
  ⟨3, 36570807124⟩,
  ⟨2, 36508920982⟩,
  ⟨3, 36413288821⟩,
  ⟨2, 36351597177⟩,
  ⟨3, 36256298600⟩,
  ⟨2, 36194837077⟩,
  ⟨3, 36099890213⟩,
  ⟨2, 36038641145⟩,
  ⟨3, 35944045664⟩,
  ⟨2, 35882990129⟩,
  ⟨3, 35788761891⟩,
  ⟨2, 35727901149⟩,
  ⟨3, 35634022302⟩,
  ⟨2, 35573373300⟩,
  ⟨3, 35479842709⟩,
  ⟨2, 35419423658⟩,
  ⟨3, 35326223308⟩,
  ⟨2, 35265997167⟩,
  ⟨3, 35173179214⟩]

theorem checkLo13 : tested false 13930 14380 19247049400516 cellsLo13 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo14 9577d8160dff61b5f8532297020f0d621ac73345baa7d5e1d8dda159698fd6c3
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo14 : List Piece := [
  ⟨2, 35113147475⟩,
  ⟨3, 35020657763⟩,
  ⟨2, 34960854640⟩,
  ⟨3, 34868710674⟩,
  ⟨2, 34809118577⟩,
  ⟨3, 34717318905⟩,
  ⟨2, 34657920139⟩,
  ⟨3, 34566481551⟩,
  ⟨2, 34507276503⟩,
  ⟨3, 34416181315⟩,
  ⟨2, 34357186187⟩,
  ⟨3, 34266433205⟩,
  ⟨2, 34207665579⟩,
  ⟨3, 34117237192⟩,
  ⟨2, 34058662046⟩,
  ⟨3, 33968608712⟩,
  ⟨2, 33910226798⟩,
  ⟨3, 33820495578⟩,
  ⟨2, 33762340070⟩,
  ⟨3, 33672947703⟩,
  ⟨2, 33615001496⟩,
  ⟨3, 33525947730⟩,
  ⟨2, 33468193606⟩,
  ⟨3, 33379494082⟩,
  ⟨2, 33321931999⟩,
  ⟨3, 33233569103⟩,
  ⟨2, 33176215249⟩,
  ⟨3, 33088188213⟩,
  ⟨2, 33031059248⟩,
  ⟨3, 32943350710⟩,
  ⟨2, 32886412850⟩,
  ⟨3, 32799071349⟩,
  ⟨2, 32742325273⟩,
  ⟨3, 32655300390⟩,
  ⟨2, 32598777582⟩,
  ⟨3, 32512085295⟩,
  ⟨2, 32455769554⟩,
  ⟨3, 32369408953⟩,
  ⟨2, 32313283914⟩,
  ⟨3, 32227270149⟩,
  ⟨2, 32171335272⟩,
  ⟨3, 32085651065⟩,
  ⟨2, 32029922253⟩,
  ⟨3, 31944567428⟩,
  ⟨2, 31889060712⟩,
  ⟨3, 31804018365⟩,
  ⟨2, 31748700380⟩,
  ⟨3, 31664017297⟩,
  ⟨2, 31608889092⟩,
  ⟨3, 31524516396⟩,
  ⟨2, 31469608498⟩,
  ⟨3, 31385561219⟩,
  ⟨2, 31330857840⟩,
  ⟨3, 31247135925⟩,
  ⟨2, 31192620467⟩,
  ⟨3, 31109238076⟩,
  ⟨2, 31054910911⟩,
  ⟨3, 30971851339⟩,
  ⟨2, 30917727861⟩,
  ⟨3, 30834990226⟩,
  ⟨2, 30781085143⟩,
  ⟨3, 30698653254⟩,
  ⟨2, 30644935616⟩,
  ⟨3, 30562855059⟩,
  ⟨2, 30509324227⟩,
  ⟨3, 30427547889⟩,
  ⟨2, 30374234044⟩,
  ⟨3, 30292776043⟩,
  ⟨2, 30239663855⟩,
  ⟨3, 30158523956⟩,
  ⟨2, 30105597816⟩,
  ⟨3, 30024789765⟩,
  ⟨2, 29972049611⟩,
  ⟨3, 29891557365⟩,
  ⟨2, 29839016865⟩,
  ⟨3, 29758840170⟩,
  ⟨2, 29706514586⟩,
  ⟨3, 29626637064⟩,
  ⟨2, 29574496292⟩,
  ⟨3, 29494961614⟩,
  ⟨2, 29443005163⟩,
  ⟨3, 29363768271⟩,
  ⟨2, 29312025521⟩,
  ⟨3, 29233100001⟩,
  ⟨2, 29181555173⟩,
  ⟨3, 29102940659⟩,
  ⟨2, 29051578811⟩,
  ⟨3, 28973288532⟩,
  ⟨2, 28922109882⟩,
  ⟨3, 28844128831⟩,
  ⟨2, 28793147104⟩,
  ⟨3, 28715473584⟩,
  ⟨2, 28664702868⟩,
  ⟨3, 28587322535⟩,
  ⟨2, 28536733390⟩,
  ⟨3, 28459687785⟩,
  ⟨2, 28409279988⟩,
  ⟨3, 28332525044⟩,
  ⟨2, 28282327164⟩,
  ⟨3, 28205876966⟩,
  ⟨2, 28155874151⟩,
  ⟨3, 28079726709⟩,
  ⟨2, 28029903994⟩,
  ⟨3, 27954073728⟩,
  ⟨2, 27904430442⟩,
  ⟨3, 27828902037⟩,
  ⟨2, 27779452566⟩,
  ⟨3, 27704224699⟩,
  ⟨2, 27654982339⟩,
  ⟨3, 27580040448⟩,
  ⟨2, 27530976484⟩,
  ⟨3, 27456361224⟩,
  ⟨2, 27407475733⟩,
  ⟨3, 27333144536⟩,
  ⟨2, 27284464703⟩,
  ⟨3, 27210430465⟩,
  ⟨2, 27161941888⟩,
  ⟨3, 27088204139⟩,
  ⟨2, 27039892252⟩,
  ⟨3, 26966463698⟩,
  ⟨2, 26918328954⟩,
  ⟨3, 26845194809⟩,
  ⟨2, 26797249245⟩,
  ⟨3, 26724408475⟩,
  ⟨2, 26676666156⟩,
  ⟨3, 26604104771⟩,
  ⟨2, 26556537710⟩,
  ⟨3, 26484294425⟩,
  ⟨2, 26436902837⟩,
  ⟨3, 26364936885⟩,
  ⟨2, 26317746516⟩,
  ⟨3, 26246070242⟩,
  ⟨2, 26199067183⟩,
  ⟨3, 26127680152⟩,
  ⟨2, 26080850720⟩,
  ⟨3, 26009764704⟩,
  ⟨2, 25963108455⟩,
  ⟨3, 25892310198⟩,
  ⟨2, 25845840253⟩,
  ⟨3, 25775327403⟩,
  ⟨2, 25729055857⟩,
  ⟨3, 25658816082⟩,
  ⟨2, 25612716478⟩,
  ⟨3, 25542786297⟩,
  ⟨2, 25496858697⟩,
  ⟨3, 25427199336⟩,
  ⟨2, 25381468754⟩,
  ⟨3, 25312091861⟩,
  ⟨2, 25266544446⟩,
  ⟨3, 25197449152⟩,
  ⟨2, 25152072295⟩,
  ⟨3, 25083270638⟩,
  ⟨2, 25038063298⟩,
  ⟨3, 24969541776⟩,
  ⟨2, 24924516158⟩,
  ⟨3, 24856273780⟩,
  ⟨2, 24811442631⟩,
  ⟨3, 24743465478⟩,
  ⟨5, 24630467950⟩,
  ⟨5, 24518571741⟩,
  ⟨5, 24407143412⟩,
  ⟨5, 24296168726⟩,
  ⟨5, 24185646266⟩,
  ⟨5, 24075562779⟩,
  ⟨5, 23965928675⟩,
  ⟨5, 23856743584⟩,
  ⟨5, 23748016291⟩,
  ⟨5, 23639711078⟩,
  ⟨5, 23531861063⟩,
  ⟨5, 23424454343⟩,
  ⟨5, 23317488234⟩,
  ⟨5, 23210950214⟩,
  ⟨5, 23104850394⟩,
  ⟨5, 22999187690⟩,
  ⟨5, 22893972269⟩,
  ⟨5, 22789167554⟩,
  ⟨5, 22684807146⟩,
  ⟨5, 22580877734⟩,
  ⟨5, 22477378512⟩,
  ⟨5, 22374296444⟩]

theorem checkLo14 : tested false 14380 14885 14298982248591 cellsLo14 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo15 1e5ea31a7f34f5939430a841ec8995172a725c1b28f89c2df0b96a9581215bf5
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo15 : List Piece := [
  ⟨5, 22271641495⟩,
  ⟨5, 22169412120⟩,
  ⟨5, 22067618024⟩,
  ⟨5, 21966224417⟩,
  ⟨5, 21865263604⟩,
  ⟨5, 21764722640⟩,
  ⟨5, 21664600331⟩,
  ⟨5, 21564884767⟩,
  ⟨5, 21465584658⟩,
  ⟨5, 21366699180⟩,
  ⟨5, 21268237618⟩,
  ⟨5, 21170166322⟩,
  ⟨5, 21072515852⟩,
  ⟨5, 20975274136⟩,
  ⟨5, 20878439982⟩,
  ⟨5, 20782001775⟩,
  ⟨5, 20685967776⟩,
  ⟨5, 20590337444⟩,
  ⟨5, 20495119156⟩,
  ⟨5, 20400280993⟩,
  ⟨5, 20305852539⟩,
  ⟨5, 20211821579⟩,
  ⟨5, 20118187138⟩,
  ⟨5, 20024937778⟩,
  ⟨5, 19932082112⟩,
  ⟨5, 19839618831⟩,
  ⟨5, 19747556202⟩,
  ⟨5, 19655863453⟩,
  ⟨5, 19564569076⟩,
  ⟨5, 19473661264⟩,
  ⟨5, 19383139020⟩,
  ⟨5, 19292991011⟩,
  ⟨5, 19203225808⟩,
  ⟨5, 19113842508⟩,
  ⟨5, 19024848504⟩,
  ⟨5, 18936214272⟩,
  ⟨5, 18847967061⟩,
  ⟨5, 18760095849⟩,
  ⟨5, 18672599290⟩,
  ⟨5, 18585466548⟩,
  ⟨5, 18498705978⟩,
  ⟨5, 18412316418⟩,
  ⟨5, 18326305051⟩,
  ⟨5, 18240643486⟩,
  ⟨5, 18155357909⟩,
  ⟨5, 18070437697⟩,
  ⟨5, 17985881159⟩,
  ⟨5, 17901678762⟩,
  ⟨5, 17817837562⟩,
  ⟨5, 17734356557⟩,
  ⟨5, 17651243170⟩,
  ⟨5, 17568469645⟩,
  ⟨5, 17486061288⟩,
  ⟨5, 17404007773⟩,
  ⟨5, 17322307482⟩,
  ⟨5, 17240951053⟩,
  ⟨5, 17159945568⟩,
  ⟨5, 17079289636⟩,
  ⟨5, 16998990927⟩,
  ⟨5, 16919022198⟩,
  ⟨5, 16839407953⟩,
  ⟨5, 16760138099⟩,
  ⟨5, 16681211426⟩,
  ⟨5, 16602618642⟩,
  ⟨5, 16524366099⟩,
  ⟨5, 16446453490⟩,
  ⟨5, 16368887276⟩,
  ⟨5, 16291641485⟩,
  ⟨5, 16214739426⟩,
  ⟨5, 16138171892⟩,
  ⟨5, 16061937413⟩,
  ⟨5, 15986027039⟩,
  ⟨5, 15910447165⟩,
  ⟨5, 15835196580⟩,
  ⟨5, 15760282306⟩,
  ⟨5, 15685679108⟩,
  ⟨5, 15611409346⟩,
  ⟨5, 15537464148⟩,
  ⟨5, 15463842117⟩,
  ⟨5, 15390534501⟩,
  ⟨5, 15317547313⟩,
  ⟨5, 15244880079⟩,
  ⟨5, 15172538790⟩,
  ⟨5, 15100499089⟩,
  ⟨5, 15028783018⟩,
  ⟨5, 14957381765⟩,
  ⟨5, 14886294191⟩,
  ⟨5, 14815511164⟩,
  ⟨5, 14745039358⟩,
  ⟨5, 14674877341⟩,
  ⟨5, 14605031613⟩,
  ⟨5, 14535478451⟩,
  ⟨5, 14466239061⟩,
  ⟨5, 14397304928⟩,
  ⟨5, 14328674961⟩,
  ⟨5, 14260340327⟩,
  ⟨5, 14192307205⟩,
  ⟨5, 14124574907⟩,
  ⟨5, 14057148769⟩,
  ⟨5, 13990006789⟩,
  ⟨5, 13923168706⟩,
  ⟨5, 13856626535⟩,
  ⟨5, 13790378976⟩,
  ⟨5, 13724417992⟩,
  ⟨5, 13658749476⟩,
  ⟨5, 13593372081⟩,
  ⟨5, 13528291560⟩,
  ⟨5, 13463486604⟩,
  ⟨5, 13398976110⟩,
  ⟨5, 13334752395⟩,
  ⟨5, 13270814208⟩,
  ⟨5, 13207153750⟩,
  ⟨5, 13143776506⟩,
  ⟨5, 13080681839⟩,
  ⟨5, 13017874537⟩,
  ⟨5, 12955334330⟩,
  ⟨5, 12893079396⟩,
  ⟨5, 12831102103⟩,
  ⟨5, 12769401658⟩,
  ⟨5, 12707970341⟩,
  ⟨5, 12646813621⟩,
  ⟨5, 12585930181⟩,
  ⟨5, 12525325428⟩,
  ⟨5, 12464979393⟩,
  ⟨5, 12404909683⟩,
  ⟨5, 12345109019⟩,
  ⟨5, 12285576286⟩,
  ⟨5, 12226304401⟩,
  ⟨5, 12167298465⟩,
  ⟨5, 12108557360⟩,
  ⟨5, 12050085814⟩,
  ⟨5, 11991865102⟩,
  ⟨5, 11933911757⟩,
  ⟨5, 11876219361⟩,
  ⟨5, 11818786263⟩,
  ⟨5, 11761605783⟩,
  ⟨5, 11704682646⟩,
  ⟨5, 11648016122⟩,
  ⟨5, 11591610598⟩,
  ⟨5, 11535448028⟩,
  ⟨5, 11479544515⟩,
  ⟨5, 11423893249⟩,
  ⟨5, 11368493224⟩,
  ⟨5, 11313337819⟩,
  ⟨5, 11258431733⟩,
  ⟨5, 11203773812⟩,
  ⟨5, 11149368620⟩,
  ⟨5, 11095198712⟩,
  ⟨5, 11041279421⟩,
  ⟨5, 10987604552⟩,
  ⟨5, 10934172761⟩,
  ⟨5, 10880977612⟩,
  ⟨5, 10828024084⟩,
  ⟨5, 10775310497⟩,
  ⟨5, 10722841838⟩,
  ⟨5, 10670600597⟩,
  ⟨5, 10618602251⟩,
  ⟨5, 10566840111⟩,
  ⟨5, 10515313389⟩,
  ⟨5, 10464015722⟩,
  ⟨5, 10412951943⟩,
  ⟨5, 10362120283⟩,
  ⟨5, 10311525621⟩,
  ⟨5, 10261151211⟩,
  ⟨5, 10211011450⟩,
  ⟨5, 10161100637⟩,
  ⟨5, 10111417312⟩,
  ⟨5, 10061956091⟩,
  ⟨5, 10012720596⟩,
  ⟨5, 9963710157⟩,
  ⟨5, 9914928682⟩,
  ⟨5, 9866360489⟩,
  ⟨5, 9818019452⟩,
  ⟨5, 9769899654⟩,
  ⟨5, 9722000291⟩,
  ⟨5, 9674315310⟩,
  ⟨5, 9626848973⟩,
  ⟨5, 9579600329⟩,
  ⟨5, 9532573202⟩,
  ⟨5, 9485752329⟩]

theorem checkLo15 : tested false 14885 15785 13550721445135 cellsLo15 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo16 bd10d6a04f1d47d047d474e3ad14a0fbe99571b811e6f20a4107c1edb6c26195
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo16 : List Piece := [
  ⟨5, 9439151215⟩,
  ⟨5, 9392764062⟩,
  ⟨5, 9346590005⟩,
  ⟨5, 9300623653⟩,
  ⟨5, 9254868651⟩,
  ⟨5, 9209324249⟩,
  ⟨5, 9163993928⟩,
  ⟨5, 9118863168⟩,
  ⟨5, 9073944792⟩,
  ⟨5, 9029233563⟩,
  ⟨5, 8984728418⟩,
  ⟨5, 8940423960⟩,
  ⟨5, 8896323956⟩,
  ⟨5, 8852427668⟩,
  ⟨5, 8808738408⟩,
  ⟨5, 8765242130⟩,
  ⟨5, 8721951292⟩,
  ⟨5, 8678860572⟩,
  ⟨5, 8635969222⟩,
  ⟨5, 8593271896⟩,
  ⟨5, 8550772363⟩,
  ⟨5, 8508469517⟩,
  ⟨5, 8466366948⟩,
  ⟨5, 8424451199⟩,
  ⟨5, 8382733961⟩,
  ⟨5, 8341210020⟩,
  ⟨5, 8299878927⟩,
  ⟨5, 8258735533⟩,
  ⟨5, 8217783194⟩,
  ⟨5, 8177021196⟩,
  ⟨5, 8136452509⟩,
  ⟨5, 8096064593⟩,
  ⟨5, 8055868545⟩,
  ⟨5, 8015859338⟩,
  ⟨5, 7976036611⟩,
  ⟨5, 7936395205⟩,
  ⟨5, 7896938532⟩,
  ⟨5, 7857665696⟩,
  ⟨5, 7818580004⟩,
  ⟨5, 7779668812⟩,
  ⟨5, 7740942967⟩,
  ⟨5, 7702398032⟩,
  ⟨5, 7664032927⟩,
  ⟨5, 7625843282⟩,
  ⟨5, 7587832161⟩,
  ⟨5, 7549998864⟩,
  ⟨5, 7512346085⟩,
  ⟨5, 7474862075⟩,
  ⟨5, 7437557282⟩,
  ⟨5, 7400427138⟩,
  ⟨5, 7363470859⟩,
  ⟨5, 7326684127⟩,
  ⟨5, 7290069953⟩,
  ⟨5, 7253627408⟩,
  ⟨5, 7217359489⟩,
  ⟨5, 7181254657⟩,
  ⟨5, 7145322841⟩,
  ⟨5, 7109559822⟩,
  ⟨5, 7073964793⟩,
  ⟨5, 7038533620⟩,
  ⟨5, 7003268990⟩,
  ⟨5, 6968170389⟩,
  ⟨5, 6933240319⟩,
  ⟨5, 6898467849⟩,
  ⟨5, 6863862554⟩,
  ⟨5, 6829420321⟩,
  ⟨5, 6795140456⟩,
  ⟨5, 6761018750⟩,
  ⟨5, 6727057953⟩,
  ⟨5, 6693257621⟩,
  ⟨5, 6659619938⟩,
  ⟨5, 6626134591⟩,
  ⟨5, 6592810772⟩,
  ⟨5, 6559644280⟩,
  ⟨5, 6526634611⟩,
  ⟨5, 6493777837⟩,
  ⟨5, 6461076616⟩,
  ⟨5, 6428530035⟩,
  ⟨5, 6396140852⟩,
  ⟨5, 6363898621⟩,
  ⟨5, 6331812333⟩,
  ⟨5, 6299878086⟩,
  ⟨5, 6268095396⟩,
  ⟨5, 6236460235⟩,
  ⟨5, 6204975247⟩,
  ⟨5, 6173639671⟩,
  ⟨5, 6142455989⟩,
  ⟨5, 6111414356⟩,
  ⟨5, 6080523268⟩,
  ⟨5, 6049779046⟩,
  ⟨5, 6019181000⟩,
  ⟨5, 5988725529⟩,
  ⟨5, 5958414963⟩,
  ⟨5, 5928248801⟩,
  ⟨5, 5898229306⟩,
  ⟨5, 5868346831⟩,
  ⟨5, 5838609810⟩,
  ⟨5, 5809014480⟩,
  ⟨5, 5779560344⟩,
  ⟨5, 5750243963⟩,
  ⟨5, 5721067476⟩,
  ⟨5, 5692030178⟩,
  ⟨5, 5663134563⟩,
  ⟨5, 5634371332⟩,
  ⟨5, 5605748443⟩,
  ⟨5, 5577262351⟩,
  ⟨5, 5548912591⟩,
  ⟨5, 5520695714⟩,
  ⟨5, 5492613873⟩,
  ⟨5, 5464666622⟩,
  ⟨5, 5436855868⟩,
  ⟨10, 5381610636⟩,
  ⟨10, 5326911990⟩,
  ⟨10, 5272731804⟩,
  ⟨10, 5219073376⟩,
  ⟨10, 5165924325⟩,
  ⟨10, 5113287818⟩,
  ⟨10, 5061151773⟩,
  ⟨10, 5009519233⟩,
  ⟨10, 4958378232⟩,
  ⟨10, 4907731765⟩,
  ⟨10, 4857568292⟩,
  ⟨10, 4807890589⟩,
  ⟨10, 4758687271⟩,
  ⟨10, 4709961021⟩,
  ⟨10, 4661700817⟩,
  ⟨10, 4613909302⟩,
  ⟨10, 4566575321⟩,
  ⟨10, 4519701791⟩,
  ⟨10, 4473277682⟩,
  ⟨10, 4427305731⟩,
  ⟨10, 4381775217⟩,
  ⟨10, 4336688770⟩,
  ⟨10, 4292035876⟩,
  ⟨10, 4247819057⟩,
  ⟨10, 4204028099⟩,
  ⟨10, 4160665361⟩,
  ⟨10, 4117720810⟩,
  ⟨10, 4075196829⟩,
  ⟨10, 4033083503⟩,
  ⟨10, 3991383109⟩,
  ⟨10, 3950086053⟩,
  ⟨10, 3909194584⟩,
  ⟨10, 3868699012⟩,
  ⟨10, 3828601689⟩,
  ⟨10, 3788893227⟩,
  ⟨10, 3749575727⟩,
  ⟨10, 3710640076⟩,
  ⟨10, 3672088353⟩,
  ⟨10, 3633911504⟩,
  ⟨10, 3596111608⟩,
  ⟨10, 3558679775⟩,
  ⟨10, 3521618049⟩,
  ⟨10, 3484917754⟩,
  ⟨10, 3448580800⟩,
  ⟨10, 3412598658⟩,
  ⟨10, 3376973246⟩,
  ⟨10, 3341696162⟩,
  ⟨10, 3306769265⟩,
  ⟨10, 3272184415⟩,
  ⟨10, 3237943279⟩,
  ⟨10, 3204037912⟩,
  ⟨10, 3170469990⟩,
  ⟨10, 3137231731⟩,
  ⟨10, 3104324630⟩,
  ⟨10, 3071741184⟩,
  ⟨10, 3039482848⟩,
  ⟨10, 3007542132⟩,
  ⟨10, 2975920578⟩,
  ⟨10, 2944610839⟩,
  ⟨10, 2913614290⟩,
  ⟨10, 2882923798⟩,
  ⟨10, 2852540830⟩,
  ⟨10, 2822458150⟩,
  ⟨10, 2792677300⟩,
  ⟨10, 2763191258⟩,
  ⟨10, 2734001389⟩,
  ⟨10, 2705100880⟩,
  ⟨10, 2676491121⟩,
  ⟨10, 2648165275⟩]

theorem checkLo16 : tested false 15785 17030 6701578232275 cellsLo16 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo17 7ea1cc41eae631eef916080077c9675a0585eb8c83223de7fcf4cd35df425d10
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo17 : List Piece := [
  ⟨10, 2620124736⟩,
  ⟨10, 2592362890⟩,
  ⟨10, 2564881001⟩,
  ⟨10, 2537672651⟩,
  ⟨10, 2510739046⟩,
  ⟨10, 2484073786⟩,
  ⟨10, 2457678207⟩,
  ⟨10, 2431546035⟩,
  ⟨10, 2405678428⟩,
  ⟨10, 2380069273⟩,
  ⟨10, 2354719747⟩,
  ⟨10, 2329623831⟩,
  ⟨10, 2304782660⟩,
  ⟨10, 2280190390⟩,
  ⟨10, 2255848013⟩,
  ⟨10, 2231749879⟩,
  ⟨10, 2207896989⟩,
  ⟨10, 2184283678⟩,
  ⟨10, 2160911019⟩,
  ⟨10, 2137773397⟩,
  ⟨10, 2114871883⟩,
  ⟨10, 2092201013⟩,
  ⟨10, 2069761720⟩,
  ⟨10, 2047548780⟩,
  ⟨10, 2025563022⟩,
  ⟨10, 2003799281⟩,
  ⟨10, 1982258461⟩,
  ⟨10, 1960935423⟩,
  ⟨10, 1939831064⟩,
  ⟨10, 1918940360⟩,
  ⟨10, 1898264215⟩,
  ⟨10, 1877797651⟩,
  ⟨10, 1857541498⟩,
  ⟨10, 1837490960⟩,
  ⟨10, 1817646832⟩,
  ⟨10, 1798004412⟩,
  ⟨10, 1778564447⟩,
  ⟨10, 1759322320⟩,
  ⟨10, 1740278774⟩,
  ⟨10, 1721429309⟩,
  ⟨10, 1702774601⟩,
  ⟨10, 1684310259⟩,
  ⟨10, 1666036947⟩,
  ⟨10, 1647950310⟩,
  ⟨10, 1630051051⟩,
  ⟨10, 1612334918⟩,
  ⟨10, 1594802539⟩,
  ⟨10, 1577449725⟩,
  ⟨10, 1560277135⟩,
  ⟨10, 1543280665⟩,
  ⟨10, 1526460950⟩,
  ⟨10, 1509813971⟩,
  ⟨10, 1493340267⟩,
  ⟨10, 1477035997⟩,
  ⟨10, 1460901660⟩,
  ⟨10, 1444933467⟩,
  ⟨10, 1429131900⟩,
  ⟨10, 1413493245⟩,
  ⟨10, 1398018040⟩,
  ⟨10, 1382702551⟩,
  ⟨10, 1367547296⟩,
  ⟨10, 1352548715⟩,
  ⟨10, 1337707235⟩,
  ⟨10, 1323019342⟩,
  ⟨10, 1308485500⟩,
  ⟨10, 1294102272⟩,
  ⟨10, 1279870110⟩,
  ⟨10, 1265785583⟩,
  ⟨10, 1251849156⟩,
  ⟨20, 1224410618⟩,
  ⟨20, 1197543946⟩,
  ⟨20, 1171237478⟩,
  ⟨20, 1145480215⟩,
  ⟨20, 1120261365⟩,
  ⟨20, 1095570311⟩,
  ⟨20, 1071396675⟩,
  ⟨20, 1047730180⟩,
  ⟨20, 1024560838⟩,
  ⟨20, 1001878793⟩,
  ⟨20, 979674385⟩,
  ⟨20, 957938112⟩,
  ⟨20, 936660690⟩,
  ⟨20, 915832947⟩,
  ⟨20, 895445944⟩,
  ⟨20, 875490858⟩,
  ⟨20, 855959065⟩,
  ⟨20, 836842076⟩,
  ⟨20, 818131591⟩,
  ⟨20, 799819441⟩,
  ⟨20, 781897602⟩,
  ⟨20, 764358226⟩,
  ⟨20, 747193602⟩,
  ⟨20, 730396164⟩,
  ⟨20, 713958500⟩,
  ⟨20, 697873303⟩,
  ⟨20, 682133432⟩,
  ⟨20, 666731892⟩,
  ⟨20, 651661789⟩,
  ⟨20, 636916392⟩,
  ⟨20, 622489085⟩,
  ⟨20, 608373354⟩,
  ⟨20, 594562857⟩,
  ⟨20, 581051332⟩,
  ⟨20, 567832659⟩,
  ⟨20, 554900831⟩,
  ⟨20, 542249948⟩,
  ⟨20, 529874241⟩,
  ⟨20, 517768028⟩,
  ⟨20, 505925767⟩,
  ⟨20, 494341987⟩,
  ⟨20, 483011360⟩,
  ⟨20, 471928643⟩,
  ⟨20, 461088687⟩,
  ⟨20, 450486452⟩,
  ⟨20, 440116990⟩,
  ⟨20, 429975476⟩,
  ⟨20, 420057148⟩,
  ⟨20, 410357342⟩,
  ⟨20, 400871503⟩,
  ⟨20, 391595138⟩,
  ⟨20, 382523873⟩,
  ⟨20, 373653401⟩,
  ⟨20, 364979505⟩,
  ⟨20, 356498047⟩,
  ⟨20, 348204974⟩,
  ⟨20, 340096318⟩,
  ⟨20, 332168182⟩,
  ⟨20, 324416756⟩,
  ⟨20, 316838291⟩,
  ⟨20, 309429123⟩,
  ⟨20, 302185663⟩,
  ⟨40, 288181830⟩,
  ⟨40, 274799488⟩,
  ⟨40, 262012379⟩,
  ⟨40, 249795309⟩,
  ⟨40, 238124074⟩,
  ⟨40, 226975461⟩,
  ⟨40, 216327172⟩,
  ⟨40, 206157816⟩,
  ⟨40, 196446868⟩,
  ⟨40, 187174627⟩,
  ⟨40, 178322200⟩,
  ⟨40, 169871463⟩,
  ⟨40, 161805024⟩,
  ⟨40, 154106211⟩,
  ⟨40, 146759039⟩,
  ⟨40, 139748176⟩,
  ⟨40, 133058921⟩,
  ⟨40, 126677191⟩,
  ⟨40, 120589477⟩,
  ⟨40, 114782843⟩,
  ⟨40, 109244884⟩,
  ⟨40, 103963720⟩,
  ⟨40, 98927965⟩,
  ⟨40, 94126719⟩,
  ⟨40, 89549534⟩,
  ⟨40, 85186410⟩,
  ⟨40, 81027766⟩,
  ⟨40, 77064432⟩,
  ⟨40, 73287630⟩,
  ⟨40, 69688953⟩,
  ⟨80, 62994142⟩,
  ⟨80, 56919710⟩,
  ⟨80, 51410457⟩,
  ⟨80, 46415876⟩,
  ⟨80, 41889763⟩,
  ⟨80, 37789882⟩,
  ⟨80, 34077635⟩,
  ⟨80, 30717768⟩,
  ⟨80, 27678091⟩,
  ⟨80, 24929232⟩,
  ⟨80, 22444397⟩,
  ⟨80, 20199158⟩,
  ⟨80, 18171253⟩,
  ⟨80, 16340403⟩,
  ⟨160, 13197673⟩,
  ⟨160, 10642340⟩,
  ⟨160, 8568050⟩,
  ⟨160, 6887030⟩,
  ⟨160, 5526970⟩]

theorem checkLo17 : tested false 17030 22080 2341084607420 cellsLo17 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLo18 8764f65cfb3f4881565f0ae4626d75f87015fc023e077ea797c35f39ed17e36d
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsLo18 : List Piece := [
  ⟨160, 4428405⟩,
  ⟨160, 3542523⟩,
  ⟨160, 2829327⟩,
  ⟨160, 2256103⟩,
  ⟨160, 1796137⟩,
  ⟨160, 1427662⟩,
  ⟨160, 1132965⟩,
  ⟨160, 897661⟩,
  ⟨160, 710090⟩,
  ⟨160, 560815⟩,
  ⟨160, 442213⟩,
  ⟨160, 348135⟩]

theorem checkLo18 : tested false 22080 24000 3259525760 cellsLo18 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateLoResult 910ea089b036d808f4d1bc9a68c9cf3d9f4eb0429c0b4bf3011c785eb5103b1b
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

theorem lower_integral {p : Parameters} (hp : p.σ = 5) :
    0.06194327 < ∫ x in (0:ℝ)..6, lowerRisk x := by
  have p0 := certified hp (by decide) checkLo00
  have p1 := certified hp (by decide) checkLo01
  have s1 := join p false 0 10655 11215 816285351120 3934442632052 4750727983172 (by decide) p0 p1
  have p2 := certified hp (by decide) checkLo02
  have s2 := join p false 0 11215 11543 4750727983172 7114190177442 11864918160614 (by decide) s1 p2
  have p3 := certified hp (by decide) checkLo03
  have s3 := join p false 0 11543 11781 11864918160614 9443876817834 21308794978448 (by decide) s2 p3
  have p4 := certified hp (by decide) checkLo04
  have s4 := join p false 0 11781 11961 21308794978448 10188963368963 31497758347411 (by decide) s3 p4
  have p5 := certified hp (by decide) checkLo05
  have s5 := join p false 0 11961 12141 31497758347411 12873161000595 44370919348006 (by decide) s4 p5
  have p6 := certified hp (by decide) checkLo06
  have s6 := join p false 0 12141 12321 44370919348006 15198144910786 59569064258792 (by decide) s5 p6
  have p7 := certified hp (by decide) checkLo07
  have s7 := join p false 0 12321 12501 59569064258792 16833146248325 76402210507117 (by decide) s6 p7
  have p8 := certified hp (by decide) checkLo08
  have s8 := join p false 0 12501 12681 76402210507117 17615666708279 94017877215396 (by decide) s7 p8
  have p9 := certified hp (by decide) checkLo09
  have s9 := join p false 0 12681 12897 94017877215396 21014407569325 115032284784721 (by decide) s8 p9
  have p10 := certified hp (by decide) checkLo10
  have s10 := join p false 0 12897 13197 115032284784721 27083856616493 142116141401214 (by decide) s9 p10
  have p11 := certified hp (by decide) checkLo11
  have s11 := join p false 0 13197 13497 142116141401214 23272222950406 165388364351620 (by decide) s10 p11
  have p12 := certified hp (by decide) checkLo12
  have s12 := join p false 0 13497 13930 165388364351620 26244983576470 191633347928090 (by decide) s11 p12
  have p13 := certified hp (by decide) checkLo13
  have s13 := join p false 0 13930 14380 191633347928090 19247049400516 210880397328606 (by decide) s12 p13
  have p14 := certified hp (by decide) checkLo14
  have s14 := join p false 0 14380 14885 210880397328606 14298982248591 225179379577197 (by decide) s13 p14
  have p15 := certified hp (by decide) checkLo15
  have s15 := join p false 0 14885 15785 225179379577197 13550721445135 238730101022332 (by decide) s14 p15
  have p16 := certified hp (by decide) checkLo16
  have s16 := join p false 0 15785 17030 238730101022332 6701578232275 245431679254607 (by decide) s15 p16
  have p17 := certified hp (by decide) checkLo17
  have s17 := join p false 0 17030 22080 245431679254607 2341084607420 247772763862027 (by decide) s16 p17
  have p18 := certified hp (by decide) checkLo18
  have s18 := join p false 0 22080 24000 247772763862027 3259525760 247776023387787 (by decide) s17 p18
  have h := s18
  rw [interval,show pt 0 = 0 by norm_num [pt],show pt 24000 = 6 by norm_num [pt]] at h
  change (∫ x in (0:ℝ)..6, -lowerRisk x) ≤ -(_ / _) at h
  rw [intervalIntegral.integral_neg] at h
  push_cast at h
  linarith only [h]

end Wits.Gaussian.V14.Outer.Debit.Late

end
end

-- V14OuterE22
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {μ : ℝ}

theorem alpha_value (hp : p.σ = 5) (hμ : μ ≤ 36)
    (hl : (∫ x in (0:ℝ)..6, lowerRisk x) ≤ R h μ)
    (ha : 0.04*(40.81-μ)^2 + R h μ-0.00168*((8.91-0.739)^2+0.62) ≤
      minimum (p.k^2) (R h) 40.81) : 0.8738 < minimum (p.k^2) (R h) 40.81 := by
  have hd := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4.81)
    (by linarith only [hμ] : 4.81 ≤ 40.81-μ) 2
  linarith only [lower_integral hp,hl,ha,hd]

def slope := Real.sqrt 0.8738-0.2*(25/40.81)

theorem slope_pos : 0.812 < slope := by
  have he : 0.9347 ≤ Real.sqrt 0.8738 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold slope
  linarith only [he]

theorem old (ht : Remote.Policy p T h) (hp : p.σ = 5) (hk : p.k^2 = 0.04)
    (hm : 0.8738 ≤ minimum (p.k^2) (R h) 40.81) :
    0.659 < slope^2 ∧ slope^2 ≤ (∫ x in Ioi 40.81, Remote.score p T h x ∂p.source) / Q p 40.81 := by
  have hd : 0 < slope := lt_trans (by norm_num) slope_pos
  have hh := (Source.suffix_moments hp).2.1
  rw [Source.excess,div_le_iff₀ (Q_pos _ _)] at hh
  let ν := p.source.restrict (Ioi 40.81)
  have he : Integrable (fun x : ℝ => x-40.81) ν :=
    ((Source.integrable p 40.81).integrable (by norm_num)).integrableOn
  have hf : Integrable (fun x : ℝ => Real.sqrt 0.8738-0.2*(x-40.81)) ν :=
    (integrable_const _).sub (he.const_mul _)
  have hi : Integrable (Remote.score p T h) p.source :=
    (ht.adm.effort.const_mul _).add ht.adm.est.integral_prod_left
  constructor
  · exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) slope_pos.le 2)
  rw [le_div_iff₀ (Q_pos _ _)]
  refine le_trans (b:=∫ x in Ioi 40.81,
    2*slope*(Real.sqrt 0.8738-0.2*(x-40.81))-slope^2 ∂p.source) ?_ ?_
  · rw [integral_sub (hf.const_mul _) (integrable_const _),integral_const_mul,
      integral_sub (integrable_const _) (he.const_mul _),integral_const_mul,
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
    have hg := mul_le_mul_of_nonneg_left hh hd.le
    unfold ν
    unfold slope Q at hg ⊢
    linarith only [hg]
  apply integral_mono_ae ((hf.const_mul _).sub (integrable_const _)) hi.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact tangent ht hk hm hd.le (le_of_lt hx)
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Average 2fbff7d7e54fca3d07812cc46bf8f8a283131e9ebecb4932ee6cd847c8a5cc66
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Source
variable {f h T : ℝ → ℝ} {a b x y μ : ℝ} {p : Parameters}

theorem centered_moment (p : Parameters) (hab : a < b) (y : ℝ) :
    (∫ x in Ioc a b, (y-x)^2 ∂p.source) =
      ((y-a-mean p a b)^2+Source.variance p a b)*mass p a b := by
  have hi := excess_integrable p a b
  have hg : IntegrableOn (fun x => (x-a)^2-2*(y-a)*(x-a)) (Ioc a b) p.source :=
    (sample p a b).sub (hi.const_mul _)
  rw [show (fun x : ℝ => (y-x)^2) = (fun x => (x-a)^2-2*(y-a)*(x-a)+(y-a)^2) from funext (fun x => by ring)]
  rw [integral_add hg (integrable_const _),integral_sub (sample p a b) (hi.const_mul _),
    integral_const_mul,setIntegral_const,smul_eq_mul,(normalized p hab).1,
    (normalized p hab).2,variance_formula p hab]
  unfold mass
  ring

theorem average (p : Parameters) (hab : a < b) (hf : Branch f a b)
    (ho : ∀ x ∈ Icc a b, Opt 0.04 (R h) x (f x)) (hy : y ∈ Icc a b) :
    row 0.04 (R h) y (intervalMean p f a b) ≤
      row 0.04 (R h) y (f y) + 0.00168*((y-a-mean p a b)^2+Source.variance p a b) := by
  let μ := intervalMean p f a b
  obtain ⟨t,ht,he⟩ := realizes p hf hab
  have hi : IntegrableOn (fun x => f x-μ) (Ioc a b) p.source :=
    (hf.integrable p).sub (integrable_const _)
  have hh : IntegrableOn (fun x => (y-x)^2) (Ioc a b) p.source :=
    (show Continuous (fun x => (y-x)^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hu : (∫ x in Ioc a b, row 0.04 (R h) y μ+0.08*(t-y)*(f x-μ) ∂p.source) ≤
      ∫ x in Ioc a b, row 0.04 (R h) y (f y)+0.00168*(y-x)^2 ∂p.source := by
    apply integral_mono_ae ((integrable_const _).add (hi.const_mul _))
      ((integrable_const _).add (hh.const_mul _))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact linear_test hf ho (Ioc_subset_Icc_self hx) hy ht he
  have hm : (∫ x in Ioc a b, f x-μ ∂p.source) = 0 := by
    rw [integral_sub (hf.integrable p) (integrable_const _),setIntegral_const,
      smul_eq_mul,mul_comm]
    unfold μ intervalMean
    rw [div_mul_cancel₀ _ (interval_mass_pos _ hab).ne',sub_self]
  rw [integral_add (integrable_const _) (hi.const_mul _),
    integral_add (integrable_const _) (hh.const_mul _),
    integral_const_mul,integral_const_mul,hm,mul_zero,add_zero,centered_moment p hab,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hu
  apply le_of_mul_le_mul_right _ (pos p hab)
  unfold mass μ at hu
  unfold mass
  linarith only [hu]

theorem alpha_cost (ht : Remote.Policy p T h) (hp : p.σ = 5) (hk : p.k^2 = 0.04)
    (hf : Branch f a b) (he : EqOn T f (Ioo a b))
    (ha : a ∈ Icc (31.90:ℝ) 32.04) (hb : 40.81 ≤ b)
    (hμ : intervalMean p f a b ≤ 36)
    (hl : (∫ x in (0:ℝ)..6, lowerRisk x) ≤ R h (intervalMean p f a b)) :
    0.8738 < minimum (p.k^2) (R h) 40.81 := by
  have hab : a < b := by linarith only [ha.2,hb]
  have ho := (Gap.traces ht hab hf he).2
  have hy : 40.81 ∈ Icc a b := ⟨by linarith only [ha.2],hb⟩
  apply alpha_value hp hμ hl
  rw [minimum_achieved (T:=f) (ho _ hy),hk]
  rw [hk] at ho
  have hs := average p hab hf ho hy
  obtain ⟨hm,hu,hv⟩ := truncated hp ha hb
  have hx : 25/a ≤ 1 := (div_le_iff₀ (by linarith only [ha.1])).mpr (by linarith only [ha.1])
  have hd := pow_le_pow_left₀
    (by linarith only [hu,hx,ha.2] : 0 ≤ 40.81-a-mean p a b)
    (by linarith only [hm,ha.1] : 40.81-a-mean p a b ≤ 8.91-0.739) 2
  unfold row at hs ⊢
  linarith only [hd,hv,hs]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22SignalVariance d6427eb92caad0df2baedff8e5c2b06bfb462f4fd9284ddc9de4001854fd19ab
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters
variable {p : Parameters} {a b x v w : ℝ} {f : ℝ → ℝ}

def fluctuation (p : Parameters) (f : ℝ → ℝ) (a b x : ℝ) := f x - intervalMean p f a b
def signalVar (p : Parameters) (f : ℝ → ℝ) (a b : ℝ) :=
  (∫ x in Ioc a b, (fluctuation p f a b x)^2 ∂p.source) / Source.mass p a b

theorem fluctuation_zero (p : Parameters) (ha : a < b) (hf : Branch f a b) :
    (∫ x in Ioc a b, fluctuation p f a b x ∂p.source) = 0 := by
  unfold fluctuation
  rw [integral_sub (hf.integrable p) (integrable_const _),setIntegral_const,
    smul_eq_mul,mul_comm,intervalMean,div_mul_cancel₀ _ (interval_mass_pos _ ha).ne',sub_self]

theorem fluctuation_bound (p : Parameters) (ha : a < b) (hf : Branch f a b)
    (hd : b-a ≤ 10) (hx : x ∈ Icc a b) : |fluctuation p f a b x| ≤ 0.42 := by
  obtain ⟨y,hy,he⟩ := realizes p hf ha
  rw [fluctuation,←he,abs_le]
  rcases le_total x y with h|h
  · obtain ⟨hl,hu⟩ := hf.difference hx.1 hy.2 h
    constructor <;> linarith only [hx.1,hy.2,hd,hl,hu]
  obtain ⟨hl,hu⟩ := hf.difference hy.1 hx.2 h
  constructor <;> linarith only [hy.1,hx.2,hd,hl,hu]

theorem ctr_integrable (p : Parameters) (hf : Branch f a b) (k : ℝ → ℝ)
    (hk : Continuous k) :
    IntegrableOn (fun x => k (fluctuation p f a b x)) (Ioc a b) p.source :=
  ((hk.comp_continuousOn (hf.continuous.sub continuousOn_const)).integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem fluctuation_min (p : Parameters) (ha : a < b) (hf : Branch f a b) (w : ℝ) :
    (∫ x in Ioc a b, (fluctuation p f a b x)^2 ∂p.source) ≤
    ∫ x in Ioc a b, (f x-w)^2 ∂p.source := by
  let e := intervalMean p f a b - w
  let F := fluctuation p f a b
  have hi : IntegrableOn F (Ioc a b) p.source := (hf.integrable p).sub (integrable_const _)
  have hq : IntegrableOn (fun x => F x^2) (Ioc a b) p.source :=
    ctr_integrable p hf (fun x => x^2) (by fun_prop)
  have hu : IntegrableOn (fun x => F x^2+2*e*F x) (Ioc a b) p.source :=
    hq.add (hi.const_mul _)
  rw [show (fun x => (f x-w)^2) = (fun x => (F x)^2+2*e*F x+e^2) by
    funext x;unfold F fluctuation e;ring]
  rw [integral_add hu (integrable_const _),integral_add hq (hi.const_mul _),
    integral_const_mul,show (∫ x in Ioc a b, F x ∂p.source) = 0 from fluctuation_zero p ha hf,
    mul_zero,add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem fluctuation_var (hp : p.σ = 5) (ha : 0 < a) (hab : a < b) (hf : Branch f a b) :
    signalVar p f a b ≤ (0.042*(25/a))^2 := by
  let m := a+Source.mean p a b
  have hm : m ∈ Icc a b := by
    have hi : (∫ x in Ioc a b, x-a ∂p.source) ≤ ∫ _ in Ioc a b, b-a ∂p.source := by
      apply integral_mono_ae (excess_integrable _ _ _) (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using sub_le_sub_right hx.2 _
    rw [setIntegral_const,smul_eq_mul,mul_comm] at hi
    have h₀ : Source.mean p a b ≤ b-a := (div_le_iff₀ (Source.pos p hab)).mpr hi
    exact ⟨le_add_of_nonneg_right (Source.mean_nonneg p hab),by unfold m;linarith only [h₀]⟩
  have he : (∫ x in Ioc a b, (f x-f m)^2 ∂p.source) ≤
      ∫ x in Ioc a b, 0.042^2*(x-a-Source.mean p a b)^2 ∂p.source := by
    have h₀ := ((hf.continuous.sub (continuousOn_const (c:=f m))).pow 2).integrableOn_compact
      (μ:=p.source) isCompact_Icc
    have h₁ := (show Continuous (fun x => 0.042^2*(x-a-Source.mean p a b)^2) by
      fun_prop).integrableOn_Icc (μ:=p.source) (a:=a) (b:=b)
    apply integral_mono_ae (h₀.mono_set Ioc_subset_Icc_self) (h₁.mono_set Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hh : |f x-f m| ≤ 0.042*|x-m| := by
      rcases le_total x m with h|h
      · obtain ⟨hl,hu⟩ := hf.difference hx.1.le hm.2 h
        rw [abs_of_nonpos (by linarith only [hl]),abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [hu]
      obtain ⟨hl,hu⟩ := hf.difference hm.1 hx.2 h
      rw [abs_of_nonneg hl,abs_of_nonneg (sub_nonneg.mpr h)]
      exact hu
    have hg := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,mul_pow,sq_abs,show x-m=x-a-Source.mean p a b by unfold m;ring] at hg
    exact hg
  rw [integral_const_mul] at he
  rw [signalVar,mul_pow]
  refine le_trans (div_le_div_of_nonneg_right ((fluctuation_min p hab hf (f m)).trans he)
    (Source.pos p hab).le) ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((Source.variance_excess hp ha hab).trans
    (pow_le_pow_left₀ (Source.mean_nonneg p hab) (Source.range hp ha hab) 2)) (sq_nonneg _)
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14Adjacent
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

open Outer Outer.Debit Outer.Debit.Late

def avgSquare (p : Parameters) (a b : ℝ) (f : ℝ → ℝ) :=
  (∫ y in Ioc a b, f y^2 ∂p.source)/Source.mass p a b

theorem array_int (p : Parameters) (hf : ContinuousOn f (Icc a b)) :
    IntegrableOn f (Ioc a b) p.source ∧ IntegrableOn (fun y => f y^2) (Ioc a b) p.source :=
  ⟨(hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self,
    ((hf.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self⟩

theorem center_copy (hf : ContinuousOn f (Icc a b))
    (he : (∫ y in Ioc a b, f y ∂p.source) = 0) (v : ℝ) :
    (∫ y in Ioc a b, (v-f y)^2 ∂p.source) =
      v^2*Source.mass p a b+(∫ y in Ioc a b, f y^2 ∂p.source) := by
  obtain ⟨hi,hj⟩ := array_int p hf
  have hu : IntegrableOn (fun y => v^2-2*v*f y) (Ioc a b) p.source :=
    (integrable_const _).sub (hi.const_mul _)
  simp_rw [sub_sq]
  rw [integral_add hu hj,integral_sub (integrable_const _) (hi.const_mul _),
    integral_const_mul,he,setIntegral_const,smul_eq_mul,Source.mass]
  ring

theorem copy_compare (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (he : (∫ y in Ioc a b, f y ∂p.source) = 0)
    (hd : (∫ y in Ioc a b, g y ∂p.source) = 0)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, A*(f x-f y)^2 ≤ B*(g x-g y)^2) :
    A*avgSquare p a b f ≤ B*avgSquare p a b g := by
  let M := Source.mass p a b
  let I := ∫ y in Ioc a b, f y^2 ∂p.source
  let J := ∫ y in Ioc a b, g y^2 ∂p.source
  have h1 : ∀ x ∈ Icc a b, A*(f x^2*M+I) ≤ B*(g x^2*M+J) := by
    intro x hx
    unfold I J M
    rw [← center_copy hf he,← center_copy hg hd,← integral_const_mul,← integral_const_mul]
    apply setIntegral_mono_on (((array_int p
      (continuousOn_const (c:=f x) |>.sub hf)).2.const_mul _))
      (((array_int p (continuousOn_const (c:=g x) |>.sub hg)).2.const_mul _)) measurableSet_Ioc
    exact fun y hy => h x hx y (Ioc_subset_Icc_self hy)
  have hi : IntegrableOn (fun x => f x^2*M+I) (Ioc a b) p.source :=
    ((array_int p hf).2.mul_const M).add (integrable_const I)
  have hj : IntegrableOn (fun x => g x^2*M+J) (Ioc a b) p.source :=
    ((array_int p hg).2.mul_const M).add (integrable_const J)
  have h2 := setIntegral_mono_on (hi.const_mul A) (hj.const_mul B) measurableSet_Ioc
    (fun x hx => h1 x (Ioc_subset_Icc_self hx))
  rw [integral_const_mul,integral_const_mul,integral_add ((array_int p hf).2.mul_const M)
    (integrable_const I),integral_add ((array_int p hg).2.mul_const M) (integrable_const J),
    integral_mul_const,integral_mul_const,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul] at h2
  have hM : 0 < M := Source.pos p hab
  rw [avgSquare,avgSquare,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hM]
  apply le_of_mul_le_mul_right _ hM
  unfold M Source.mass I J at h2
  unfold M Source.mass
  linarith only [h2]

theorem row_gap (hf : Branch f a b) (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    0.021^2*(x-y)^2 ≤ (f x-f y)^2 ∧ (f x-f y)^2 ≤ 0.042^2*(x-y)^2 := by
  have hs (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      0.021^2*(y-x)^2 ≤ (f y-f x)^2 ∧ (f y-f x)^2 ≤ 0.042^2*(y-x)^2 := by
    obtain ⟨h1,h2⟩ := hf.difference hx.1 hy.2 hxy
    rw [← mul_pow,← mul_pow]
    refine ⟨pow_le_pow_left₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr hxy)) ?_ 2,
      pow_le_pow_left₀ h1 h2 2⟩
    rcases hxy.eq_or_lt with rfl|hh
    · simp
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hh
      (hf.continuous.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz => (hf.derivs z (Ioo_subset_Ioo hx.1 hy.2 hz)).1.hasDerivAt)
    have h3 := hl t (Ioo_subset_Ioo hx.1 hy.2 ht)
    rwa [he,le_div_iff₀ (sub_pos.mpr hh)] at h3
  rcases le_total y x with h|h
  · exact hs _ _ hy hx h
  rw [sub_sq_comm x y,sub_sq_comm (f x) (f y)]
  exact hs _ _ hx hy h
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentVariance 53f339eb4b5c3151caba97247ee8aa6bd17af5fbc2c801b319a52e0690e5b6cf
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

open Outer Outer.Debit Outer.Debit.Late

theorem source_center (p : Parameters) (hab : a < b) :
    (∫ x in Ioc a b, x-a-Source.mean p a b ∂p.source) = 0 := by
  rw [integral_sub (excess_integrable _ _ _) (integrable_const _),
    (Source.normalized p hab).1,setIntegral_const,smul_eq_mul,Source.mass]
  ring

theorem independent_copy (p : Parameters) (hab : a < b) (hf : Branch f a b)
    (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x) :
    0.021^2*Source.variance p a b ≤ signalVar p f a b ∧
    signalVar p f a b ≤ 0.042^2*Source.variance p a b := by
  let u := fun x => x-a-Source.mean p a b
  let v := fluctuation p f a b
  have hu : ContinuousOn u (Icc a b) := by unfold u; fun_prop
  have hv : ContinuousOn v (Icc a b) := hf.continuous.sub continuousOn_const
  have he (x y : ℝ) : u x-u y = x-y := by unfold u; ring
  have hd (x y : ℝ) : v x-v y = f x-f y := by unfold v fluctuation; ring
  have h1 : (∫ x in Ioc a b, u x ∂p.source) = 0 := source_center p hab
  have h2 : (∫ x in Ioc a b, v x ∂p.source) = 0 := fluctuation_zero p hab hf
  have h3 := copy_compare (A:=0.021^2) (B:=1) hab hu hv h1 h2 (by
    intro x hx y hy
    rw [he,hd,one_mul]
    exact (row_gap hf hl hx hy).1)
  have h4 := copy_compare (A:=1) (B:=0.042^2) hab hv hu h2 h1 (by
    intro x hx y hy
    rw [he,hd,one_mul]
    exact (row_gap hf hl hx hy).2)
  rw [one_mul] at h3 h4
  exact ⟨h3,h4⟩

theorem signal_variance (p : Parameters) (hab : a < b) (hf : Branch f a b)
    (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x) (hs : Source.variance p a b < 5.75) :
    signalVar p f a b < 0.0102 := by
  linarith only [(independent_copy p hab hf hl).2,hs]

theorem displacement_mean (p : Parameters) (hab : a < b) (hf : Branch f a b) :
    (∫ x in Ioc a b, f x-f a ∂p.source)/Source.mass p a b ≤ 0.042*Source.mean p a b := by
  rw [Source.mean,← mul_div_assoc,div_le_div_iff_of_pos_right (Source.pos p hab),
    ← integral_const_mul]
  apply setIntegral_mono_on ((hf.integrable p).sub (integrable_const _))
    ((excess_integrable _ _ _).const_mul _) measurableSet_Ioc
  intro x hx
  exact (hf.difference le_rfl hx.2 hx.1.le).2
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentMoment d088a0b6693ef71b4ca6ef4f57d884a3b1dc3927eca6dd93c8cc3ad7a21e97ae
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

def moment0 (ℓ r : ℝ) (f : ℝ → ℝ) := ∫ x in ℓ..r, f x
def moment1 (ℓ r : ℝ) (f : ℝ → ℝ) := ∫ x in ℓ..r, x*f x
def moment2 (ℓ r : ℝ) (f : ℝ → ℝ) := ∫ x in ℓ..r, x^2*f x
def centre (ℓ r : ℝ) (f : ℝ → ℝ) := moment1 ℓ r f/moment0 ℓ r f
def scatter (ℓ r : ℝ) (f : ℝ → ℝ) := moment2 ℓ r f/moment0 ℓ r f-(centre ℓ r f)^2

theorem moment0_pos (hf : Continuous f) (hp : ∀ x, 0 < f x) (h : ℓ < r) :
    0 < moment0 ℓ r f :=
  intervalIntegral.integral_pos h hf.continuousOn (fun x _ => (hp x).le)
    ⟨ℓ,left_mem_Icc.mpr h.le,hp _⟩

theorem centre_in (hf : Continuous f) (hp : ∀ x, 0 < f x) (h : ℓ < r) :
    centre ℓ r f ∈ Ioo ℓ r := by
  have hI := moment0_pos hf hp h
  have hn : Continuous (fun x => x*f x) := continuous_id'.fun_mul hf
  constructor
  · rw [centre,lt_div_iff₀ hI,moment0,moment1,← sub_pos,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hn.intervalIntegrable _ _)
        ((continuous_const.fun_mul hf).intervalIntegrable _ _)]
    refine intervalIntegral.integral_pos h (by fun_prop) (fun x hx => ?_) ⟨r,right_mem_Icc.mpr h.le,?_⟩
    · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hx.1.le (hp _).le)
    exact sub_pos.mpr (mul_lt_mul_of_pos_right h (hp _))
  rw [centre,div_lt_iff₀ hI,moment0,moment1,← sub_pos,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((continuous_const.fun_mul hf).intervalIntegrable _ _)
      (hn.intervalIntegrable _ _)]
  refine intervalIntegral.integral_pos h (by fun_prop) (fun x hx => ?_) ⟨ℓ,left_mem_Icc.mpr h.le,?_⟩
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hx.2 (hp _).le)
  exact sub_pos.mpr (mul_lt_mul_of_pos_right h (hp _))

theorem polynomial_moment (hf : Continuous f) (ℓ r B A : ℝ) :
    (∫ x in ℓ..r, (x^2+B*x+A)*f x) =
      moment2 ℓ r f+B*moment1 ℓ r f+A*moment0 ℓ r f := by
  have h1 : Continuous (fun x => B*(x*f x)) := by fun_prop
  have h2 : Continuous (fun x => x^2*f x) := by fun_prop
  have h3 : Continuous (fun x => A*f x) := by fun_prop
  simp_rw [add_mul,mul_assoc B]
  erw [intervalIntegral.integral_add ((h2.add h1).intervalIntegrable _ _)
    (h3.intervalIntegrable _ _),intervalIntegral.integral_add (h2.intervalIntegrable _ _)
    (h1.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rfl

theorem normalization (hf : Continuous f) (ℓ r B A a : ℝ) :
    (∫ x in ℓ..r, (x^2+B*x+A)*(a*f x)) =
      a*(moment2 ℓ r f+B*moment1 ℓ r f+A*moment0 ℓ r f) := by
  rw [← polynomial_moment hf,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun _ _ => by ring)

theorem scatter_compare (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x) (h : ℓ < r)
    (he : centre ℓ r f = centre ℓ r g)
    (hd : ∀ x ∈ Icc ℓ r, (x^2+B*x+A)*f x ≤
      (x^2+B*x+A)*(moment0 ℓ r f/moment0 ℓ r g*g x)) :
    scatter ℓ r f ≤ scatter ℓ r g := by
  have h1 : (∫ x in ℓ..r, (x^2+B*x+A)*f x) ≤
      ∫ x in ℓ..r, (x^2+B*x+A)*(moment0 ℓ r f/moment0 ℓ r g*g x) :=
    intervalIntegral.integral_mono_on h.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hd
  rw [polynomial_moment hf,normalization hg] at h1
  have hI := moment0_pos hf hp h
  have hJ := moment0_pos hg hq h
  rw [scatter,scatter,he,sub_le_sub_iff_right,div_le_div_iff₀ hI hJ]
  rw [centre,centre,div_eq_div_iff hI.ne' hJ.ne'] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hJ] at h1
  linarith only [h1,congrArg (fun z => B*z) he]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentSinh fb6a9b579836c46c6626527ea46888beecc180f2a9c1127a07a3cc1ba8195c2d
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

open Real (cosh sinh)

theorem positive_primitive (h0 : f 0=0) (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x ≥ 0, 0 ≤ g x) : ∀ x ≥ 0, 0 ≤ f x := by
  have h : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hf t).deriv]
    exact hg t (interior_subset ht)
  intro x hx
  exact h0.symm.le.trans (h (le_refl (0:ℝ)) hx hx)

def step0 (x : ℝ) := 5*x^2+(x^2-3)*cosh (2*x)+3
def step1 (x : ℝ) := 10*x+2*x*cosh (2*x)+2*(x^2-3)*sinh (2*x)
def step2 (x : ℝ) := 10+(4*x^2-10)*cosh (2*x)+8*x*sinh (2*x)
def step3 (x : ℝ) := 24*x*cosh (2*x)+(8*x^2-12)*sinh (2*x)
def step4 (x : ℝ) := 16*x^2*cosh (2*x)+64*x*sinh (2*x)

theorem steps (x : ℝ) :
    HasDerivAt step0 (step1 x) x ∧ HasDerivAt step1 (step2 x) x ∧
    HasDerivAt step2 (step3 x) x ∧ HasDerivAt step3 (step4 x) x := by
  have hd := hasDerivAt_id' x
  have hc := (Real.hasDerivAt_cosh (2*x)).comp x (hd.const_mul 2)
  have hs := (Real.hasDerivAt_sinh (2*x)).comp x (hd.const_mul 2)
  refine ⟨?_,?_,?_,?_⟩
  · convert ((((hd.pow 2).const_mul 5).add (((hd.pow 2).sub_const 3).mul hc)).add_const 3) using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    unfold step1
    try simp only [Function.comp_apply]
    ring
  · convert (((hd.const_mul 10).add ((hd.const_mul 2).mul hc)).add
       ((((hd.pow 2).sub_const 3).const_mul 2).mul hs)) using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    unfold step2
    try simp only [Function.comp_apply]
    ring
  · convert ((((((hd.pow 2).const_mul 4).sub_const 10).mul hc).const_add 10).add
       ((hd.const_mul 8).mul hs)) using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    unfold step3
    try simp only [Function.comp_apply]
    ring
  convert (((hd.const_mul 24).mul hc).add ((((hd.pow 2).const_mul 8).sub_const 12).mul hs)) using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  unfold step4
  try simp only [Function.comp_apply]
  ring

theorem sinh_le_pos (hx : 0 ≤ x) : (1-x^2/3)*sinh x^2 ≤ x^2 := by
  have h4 (z : ℝ) (hz : 0 ≤ z) : 0 ≤ step4 z := by
    have h : 0 ≤ sinh (2*z) := (Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ 2*z)).trans'
      (by positivity)
    have ht := Real.cosh_pos (2*z)
    unfold step4
    positivity
  have h3 := positive_primitive (f:=step3) (by norm_num [step3])
    (fun z => (steps z).2.2.2) h4
  have h2 := positive_primitive (f:=step2) (by norm_num [step2])
    (fun z => (steps z).2.2.1) h3
  have h1 := positive_primitive (f:=step1) (by norm_num [step1])
    (fun z => (steps z).2.1) h2
  have h0 := positive_primitive (f:=step0) (by norm_num [step0])
    (fun z => (steps z).1) h1 x hx
  have he : cosh (2*x) = 2*sinh x^2+1 := by
    rw [two_mul,Real.cosh_add]
    linarith only [Real.cosh_sq_sub_sinh_sq x]
  rw [step0,he] at h0
  linarith only [h0]

theorem sinh_le (x : ℝ) : (1-x^2/3)*sinh x^2 ≤ x^2 := by
  rcases le_total 0 x with h|h
  · exact sinh_le_pos h
  simpa [Real.sinh_neg] using sinh_le_pos (neg_nonneg.mpr h)
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentTiltVar 98e2731d96e82e65e12104ac111b910923d4fb030b4381fc10a5addb3df7e99f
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

open Real (sinh)

theorem tilt_identity (ℓ r θ : ℝ) :
    θ^2*(tiltS ℓ r θ*tiltI ℓ r θ-tiltM ℓ r θ ^ 2) =
      tiltI ℓ r θ ^ 2-(r-ℓ)^2*(exp (θ*r)*exp (θ*ℓ)) := by
  obtain ⟨hI,hM,hS⟩ := tilt_relations ℓ r θ
  calc
    _ = (r^2*exp (θ*r)-ℓ^2*exp (θ*ℓ))*(exp (θ*r)-exp (θ*ℓ))-
      2*(r*exp (θ*r)-ℓ*exp (θ*ℓ)-tiltI ℓ r θ)*tiltI ℓ r θ-
      (r*exp (θ*r)-ℓ*exp (θ*ℓ)-tiltI ℓ r θ)^2 := by
        rw [← hS,← hM,← hI]
        ring
    _ = _ := by ring

theorem tilt_sinh (ℓ r θ : ℝ) :
    θ^2*tiltI ℓ r θ ^ 2 =
      4*(exp (θ*r)*exp (θ*ℓ))*sinh (θ*(r-ℓ)/2)^2 := by
  let z := θ*(r-ℓ)/2
  let m := exp (θ*(r+ℓ)/2)
  have hR : exp (θ*r) = m*exp z := by unfold m z;rw [← Real.exp_add];ring_nf
  have hL : exp (θ*ℓ) = m*exp (-z) := by unfold m z;rw [← Real.exp_add];ring_nf
  have hP : exp (θ*r)*exp (θ*ℓ) = m^2 := by
    rw [hR,hL,mul_mul_mul_comm,← Real.exp_add z (-z),add_neg_cancel,Real.exp_zero,mul_one,sq]
  rw [← mul_pow,(tilt_relations ℓ r θ).1,hP,hR,hL,Real.sinh_eq]
  unfold z
  ring

theorem variance_zero (ℓ r : ℝ) :
    tiltS ℓ r 0*tiltI ℓ r 0-tiltM ℓ r 0 ^ 2 =
      ((r-ℓ)^2/12)*tiltI ℓ r 0 ^ 2 := by
  simp only [tiltS,tiltI,tiltM,zero_mul,Real.exp_zero,mul_one,
    intervalIntegral.integral_const,smul_eq_mul,integral_id,integral_pow]
  norm_num
  ring

def tiltVariance (ℓ r θ : ℝ) := tiltS ℓ r θ/tiltI ℓ r θ - (tiltMean ℓ r θ)^2

theorem variance_uniform (hab : ℓ < r) : tiltVariance ℓ r 0 = (r-ℓ)^2/12 := by
  have hn := (tilt_pos hab 0).ne'
  rw [tiltVariance,tiltMean,div_pow]
  grind only [congrArg (fun x => x*tiltI ℓ r 0) (variance_zero ℓ r)]

theorem variance_tilt (hab : ℓ < r) (ht : θ ≠ 0) (hz : z=θ*(r-ℓ)/2) :
    tiltVariance ℓ r θ = (r-ℓ)^2*(1/z^2-1/sinh z^2)/4 := by
  have hI := tilt_pos hab θ
  have hE := tilt_sinh ℓ r θ
  rw [← hz] at hE
  have hn : sinh z ≠ 0 := by
    intro hh
    rw [hh,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hE
    exact (by positivity : 0 < θ^2*tiltI ℓ r θ ^ 2).ne hE.symm
  have hz' : z ≠ 0 := by rw [hz];exact div_ne_zero (mul_ne_zero ht (sub_pos.mpr hab).ne') (by norm_num)
  have hV : θ^2*tiltVariance ℓ r θ*tiltI ℓ r θ ^ 2 =
      tiltI ℓ r θ ^ 2-(r-ℓ)^2*(exp (θ*r)*exp (θ*ℓ)) := by
    rw [← tilt_identity,tiltVariance,tiltMean]
    (simp only [div_pow,mul_pow]; field_simp)
  apply mul_right_cancel₀ (sq_pos_of_ne_zero hI.ne').ne'
  apply mul_left_cancel₀ (sq_pos_of_ne_zero ht).ne'
  rw [← mul_assoc,hV]
  rw [show (r-ℓ)^2*(1/z^2-1/sinh z^2)/4 = 1/θ^2-(r-ℓ)^2/(4*sinh z^2) by
    rw [mul_sub,sub_div]
    congr 1
    · rw [hz]; have := sub_pos.mpr hab;field_simp;ring
    ring]
  rw [show θ^2*((1/θ^2-(r-ℓ)^2/(4*sinh z^2))*tiltI ℓ r θ^2)=
    tiltI ℓ r θ^2-(r-ℓ)^2*(θ^2*tiltI ℓ r θ^2)/(4*sinh z^2) by field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring,
    hE]
  field_simp

theorem variance_le (ℓ r θ : ℝ) :
    tiltS ℓ r θ*tiltI ℓ r θ-tiltM ℓ r θ ^ 2 ≤ ((r-ℓ)^2/12)*tiltI ℓ r θ ^ 2 := by
  by_cases ht : θ = 0
  · rw [ht,variance_zero]
  have h := mul_le_mul_of_nonneg_left (sinh_le (θ*(r-ℓ)/2))
    (show 0 ≤ 4*(exp (θ*r)*exp (θ*ℓ)) by positivity)
  rw [← mul_assoc _ (1-_),mul_right_comm _ (1-_),← tilt_sinh] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ht)
  rw [tilt_identity]
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ht)
  linarith only [h]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentGaussian 441ffab31675ec2e72e5d0a73454cf4dec9f4eadcb0c19947783c29244b091e0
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

theorem log_concave (hp : p.σ = 5) (ha : 0 < A) (ht : t ∈ Icc 0 1) (θ x y : ℝ) :
    (1-t)*log (dens p x/(A*exp (θ*x)))+t*log (dens p y/(A*exp (θ*y))) ≤
    log (dens p ((1-t)*x+t*y)/(A*exp (θ*((1-t)*x+t*y)))) := by
  have hh (u : ℝ) : log (dens p u/(A*exp (θ*u))) =
      log (unitFactor/5)-u^2/50-log A-θ*u := by
    rw [Geo.dens_exp hp,Real.log_div (by have := norm_pos; positivity) (by positivity),
      Real.log_mul (by have := norm_pos; positivity) (by positivity),Real.log_exp,
      Real.log_mul ha.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [hh,hh,hh]
  linarith only [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (x-y))]

theorem crossing (hc : c ≤ d)
    (hh : ∀ x ∈ Icc ℓ r, g x < f x ↔ x ∈ Ioo c d)
    (x : ℝ) (hx : x ∈ Icc ℓ r) :
    (x-c)*(x-d)*f x ≤ (x-c)*(x-d)*g x := by
  by_cases h : x ∈ Ioo c d
  · exact mul_le_mul_of_nonpos_left ((hh x hx).mpr h).le
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.1.le) (sub_nonpos.mpr h.2.le))
  have he := le_of_not_gt (mt (hh x hx).mp h)
  apply mul_le_mul_of_nonneg_left he
  rcases le_or_gt x c with h1|h1
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr (h1.trans hc))
  exact mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr
    (le_of_not_gt fun h2 => h ⟨h1,h2⟩))

theorem crossing_compare (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x) (h : ℓ < r)
    (he : centre ℓ r f = centre ℓ r g) (hc : c ≤ d)
    (hh : ∀ x ∈ Icc ℓ r, moment0 ℓ r f/moment0 ℓ r g*g x < f x ↔ x ∈ Ioo c d) :
    scatter ℓ r f ≤ scatter ℓ r g := by
  apply scatter_compare (B:=-(c+d)) (A:=c*d) hf hg hp hq h he
  intro x hx
  rw [show x^2+ -(c+d)*x+c*d=(x-c)*(x-d) by ring]
  exact crossing hc hh x hx

theorem normal_tilt (hp : p.σ=5) (h : ℓ < r) :
    ∃ θ, tiltMean ℓ r θ = centre ℓ r (dens p) ∧ scatter ℓ r (dens p) ≤ tiltVariance ℓ r θ := by
  have hf := Outer.continuous_dens hp
  have hh (x : ℝ) : 0 < dens p x := gaussianPDFReal_pos _ _ _ p.Vpos
  obtain ⟨θ,hθ⟩ := tilt_exists (centre_in hf hh h)
  let g := fun x => exp (θ*x)
  have hg : Continuous g := by unfold g; fun_prop
  let v := moment0 ℓ r (dens p)/moment0 ℓ r g
  have hv : 0 < v := div_pos (moment0_pos hf hh h)
    (moment0_pos hg (fun x => Real.exp_pos _) h)
  refine ⟨θ,hθ,?_⟩
  apply scatter_compare (B:=50*θ) (A:=50*(log v-log (unitFactor/5))) hf hg hh
    (fun x => Real.exp_pos _) h (show centre ℓ r (dens p)=centre ℓ r g from hθ.symm)
  intro x _
  have hv' : 0 < v*g x := mul_pos hv (Real.exp_pos _)
  have hl : log (v*g x)-log (dens p x) =
      (x^2+50*θ*x+50*(log v-log (unitFactor/5)))/50 := by
    rw [Real.log_mul hv.ne' (Real.exp_pos _).ne',Real.log_exp,Geo.dens_exp hp,Real.log_mul (by have := norm_pos; positivity)
      (Real.exp_pos _).ne',Real.log_exp]
    ring
  rcases le_total (dens p x) (v*g x) with he|he
  · exact mul_le_mul_of_nonneg_left he (by linarith only [hl,Real.log_le_log (hh x) he])
  exact mul_le_mul_of_nonpos_left he (by linarith only [hl,Real.log_le_log hv' he])

theorem normal_variance (hp : p.σ=5) (h : ℓ < r) :
    scatter ℓ r (dens p) ≤ (r-ℓ)^2/12 := by
  obtain ⟨θ,_,ht⟩ := normal_tilt hp h
  apply ht.trans
  have hn := tilt_pos h θ
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hn.ne')
  refine le_trans (le_of_eq ?_) (variance_le ℓ r θ)
  rw [tiltVariance,tiltMean,div_pow]
  field_simp
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRational c7bee8a9c43e45bfea4c66be255b7519e72059202a27facf999901e8ad0d6a74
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

def millA (x : ℝ) := 25*x^9+27500*x^7+9187500*x^5+1031250000*x^3+28271484375*x
def millB (x : ℝ) := x^10+1125*x^8+393750*x^6+49218750*x^4+1845703125*x^2+9228515625
def millA' (x : ℝ) := 225*x^8+192500*x^6+45937500*x^4+3093750000*x^2+28271484375
def millB' (x : ℝ) := 10*x^9+9000*x^7+2362500*x^5+196875000*x^3+3691406250*x
def limitError (p : Parameters) (x : ℝ) := millA x/millB x * dens p x-Geo.tail p x

theorem mill_positive (x : ℝ) : 0 < millB x := by unfold millB; positivity

theorem mill_derivs (x : ℝ) :
    HasDerivAt millA (millA' x) x ∧ HasDerivAt millB (millB' x) x := by
  have h := hasDerivAt_id' x
  constructor
  · refine HasDerivAt.congr_deriv ((((((h.fun_pow 9).const_mul 25).fun_add ((h.fun_pow 7).const_mul 27500)).fun_add
      ((h.fun_pow 5).const_mul 9187500)).fun_add ((h.fun_pow 3).const_mul 1031250000)).fun_add
      (h.const_mul 28271484375)) (Eq.symm ?_)
    unfold millA'
    ring
  refine HasDerivAt.congr_deriv ((((((h.pow 10).add ((h.pow 8).const_mul 1125)).add
    ((h.pow 6).const_mul 393750)).add ((h.pow 4).const_mul 49218750)).add
    ((h.pow 2).const_mul 1845703125)).add_const 9228515625) (Eq.symm ?_)
  unfold millB'
  ring

theorem mill_rec (x : ℝ) :
    (millA' x*millB x-millA x*millB' x)+millB x^2-x/25*(millA x*millB x) =
    346069335937500000000 := by
  unfold millA' millB' millA millB
  ring

theorem error_diff (hp : p.σ=5) (x : ℝ) :
    HasDerivAt (limitError p) (346069335937500000000*dens p x/(millB x)^2) x := by
  have h0 := (mill_positive x).ne'
  obtain ⟨hA,hB⟩ := mill_derivs x
  refine HasDerivAt.congr_deriv ((((hA.fun_div hB h0).fun_mul (Geo.dens_diff hp x)).fun_sub (Geo.tail_diff hp x))) (Eq.symm ?_)
  rw [← mill_rec x]
  field_simp
  ring

theorem error_mono (hp : p.σ=5) : Monotone (limitError p) := by
  apply monotone_of_deriv_nonneg (fun x => (error_diff hp x).differentiableAt)
  intro x
  rw [(error_diff hp x).deriv]
  have h : 0 < dens p x := gaussianPDFReal_pos _ _ _ p.Vpos
  positivity

theorem mill_bound (hx : 1 ≤ x) : millA x/millB x ≤ 25 := by
  rw [div_le_iff₀ (mill_positive x)]
  have h1 : x*millA x ≤ 25*millB x := by
    rw [← sub_nonneg,show 25*millB x-x*millA x =
      625*x^8 + 656250*x^6 + 199218750*x^4 + 17871093750*x^2 + 230712890625 by
      unfold millA millB;ring]
    positivity
  have h2 : 0 ≤ x := by linarith
  exact (le_mul_of_one_le_left (by unfold millA;positivity) hx).trans h1

theorem mills_lower (hp : p.σ=5) (a : ℝ) : millA a/millB a * dens p a ≤ Geo.tail p a := by
  rw [← sub_nonpos]
  have h0 := (Geo.dens_decay hp).const_mul (25:ℝ)
  rw [mul_zero] at h0
  apply ge_of_tendsto h0
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop 1] with x hx h1
  exact (error_mono hp hx).trans ((sub_le_self _ (Geo.tpos p x).le).trans
    (mul_le_mul_of_nonneg_right (mill_bound h1) (gaussianPDFReal_pos _ _ _ p.Vpos).le))
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentResidual 8bedab027b1e3befc1ca14522e9b50901767a44e651536ab024e35485b6c9654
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

def excess (p : Parameters) (a : ℝ) := 25*Geo.hazard p a-a

theorem excess_pos (hp : p.σ=5) (a : ℝ) : 0 < excess p a := by
  rw [excess,sub_pos,Geo.hazard,← mul_div_assoc,lt_div_iff₀ (Geo.tpos p a)]
  exact Geo.strict_revenue hp a

theorem excess_mono (hp : p.σ=5) : Antitone (excess p) := by
  have hh (a : ℝ) : HasDerivAt (excess p) (25*deriv (Geo.hazard p) a-1) a :=
    (((Geo.hazard_diff hp a).differentiableAt.hasDerivAt).const_mul 25).sub (hasDerivAt_id' a)
  apply antitone_of_deriv_nonpos (fun a => (hh a).differentiableAt)
  intro a
  rw [(hh a).deriv]
  linarith only [Geo.hazard_ceiling hp a]

theorem excess_exact (hp : p.σ=5) (a : ℝ) :
    (∫ x, x-a ∂ProbabilityTheory.cond p.source (Ioi a)) = excess p a := by
  have hi : Integrable (fun x : ℝ => x) p.source :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr p.source_moment.1 |>.integrable
      (by norm_num)
  rw [Geo.conditional_formula,integral_sub hi.integrableOn (integrable_const _),
    Geo.revenue hp,setIntegral_const,smul_eq_mul,sub_div,
    show p.source.real (Ioi a)=Geo.tail p a from rfl,mul_comm (Geo.tail p a),
    mul_div_cancel_right₀ _ (Geo.tpos p a).ne',excess,Geo.hazard,mul_div_assoc]

theorem excess_cap (hp : p.σ=5) (ha : 0 < a+c)
    (he : 25 < (a+c)*(millA a/millB a)) : excess p a < c := by
  have h : 0 < dens p a := gaussianPDFReal_pos _ _ _ p.Vpos
  rw [excess,sub_lt_iff_lt_add,add_comm c,Geo.hazard,← mul_div_assoc,
    div_lt_iff₀ (Geo.tpos p a)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (mills_lower hp a) ha.le)
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right he h

theorem excess_limits (hp : p.σ=5) :
    excess p 6.45 < 2.39 ∧ excess p 13.9 < 1.5 := by
  constructor <;> apply excess_cap hp (by norm_num) <;> norm_num [millA,millB]

open Outer.Debit.Source

theorem branch_excess (hp : p.σ=5) (ha : a < b) : Outer.Debit.Source.mean p a b ≤ excess p a := by
  have hi : Integrable (fun x : ℝ => x) p.source :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr p.source_moment.1 |>.integrable
      (by norm_num)
  have hh : (∫ x in Ioc a b, x ∂p.source) = 25*dens p a-25*dens p b := by
    rw [eq_sub_iff_add_eq,← Geo.revenue hp,← Geo.revenue hp,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi.integrableOn hi.integrableOn,
      Ioc_union_Ioi_eq_Ioi ha.le]
  rw [Outer.Debit.Source.mean,integral_sub hi.integrableOn (integrable_const _),hh,setIntegral_const,smul_eq_mul,
    mass,mul_comm (p.source.real _),sub_div,mul_div_cancel_right₀ _ (Outer.interval_mass_pos p ha).ne',
    excess,sub_le_sub_iff_right,Geo.hazard,← mul_div_assoc,div_le_div_iff₀
      (Outer.interval_mass_pos p ha) (Geo.tpos p a),Geo.span p ha.le]
  have h := (Geo.hazard_mono hp ha).le
  rw [Geo.hazard,Geo.hazard,div_le_div_iff₀ (Geo.tpos p a) (Geo.tpos p b)] at h
  linarith only [h]

theorem late_variance (hp : p.σ=5) (ha : 6.45 ≤ a) (hab : a < b) :
    Outer.Debit.Source.variance p a b < 2.39^2 ∧ (2.39:ℝ)^2 < 5.75 := by
  have hh := (branch_excess hp hab).trans ((excess_mono hp) ha)
  exact ⟨(variance_excess hp (by linarith) hab).trans_lt
    (pow_lt_pow_left₀ (hh.trans_lt (excess_limits hp).1) (mean_nonneg p hab) (by decide : 2 ≠ 0)),
    by norm_num⟩

theorem branch_prior (hp : p.σ=5) (hab : a < b) (h : H ≤ 0.042*Outer.Debit.Source.mean p a b) :
    (6.45 ≤ a → H < 0.11) ∧ (13.9 ≤ a → H < 0.075) := by
  constructor
  · intro h1
    linarith only [h,branch_excess hp hab,excess_mono hp h1,(excess_limits hp).1]
  intro h1
  linarith only [h,branch_excess hp hab,excess_mono hp h1,(excess_limits hp).2]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentLink b9db4339dca7fd1fb6ba0cead2b5d6f3b42d22c29fefe5924eeb46d5202d86e6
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

theorem mass_density (p : Parameters) (hab : a < b) :
    mass p a b = moment0 a b (dens p) := by
  have h := integrate_density p (fun _ => 1) hab.le
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  simpa [mass,moment0] using h

theorem centre_density (p : Parameters) (hab : a < b) :
    a+Outer.Debit.Source.mean p a b = centre a b (dens p) := by
  have hi := continuous_id'.integrableOn_Icc (μ:=p.source) (a:=a) (b:=b)
  rw [Outer.Debit.Source.mean,integral_sub (hi.mono_set Ioc_subset_Icc_self) (integrable_const _),
    setIntegral_const,smul_eq_mul,mul_comm (p.source.real _),integrate_density p _ hab.le,
    centre,moment1,← mass_density p hab]
  change _+(_-a*mass p a b)/mass p a b=_
  rw [sub_div,mul_div_cancel_right₀ _ (pos p hab).ne']
  ring

theorem scatter_density (hp : p.σ=5) (hab : a < b) :
    Outer.Debit.Source.variance p a b = scatter a b (dens p) := by
  let m := centre a b (dens p)
  have he : (fun x => (x-a-Outer.Debit.Source.mean p a b)^2) = (fun x => x^2+(-2*m)*x+m^2) := by
    ext x
    unfold m
    rw [← centre_density p hab]
    ring
  rw [Outer.Debit.Source.variance,he,integrate_density p _ hab.le,
    polynomial_moment (Outer.continuous_dens hp),mass_density p hab,scatter]
  have h1 : 0 < moment0 a b (dens p) := by rw [← mass_density p hab]; exact pos p hab
  unfold m centre
  field_simp
  ring

theorem small_variance (hp : p.σ=5) (hab : a < b) (h : b-a ≤ 8.30) :
    Outer.Debit.Source.variance p a b < 5.75 := by
  rw [scatter_density hp hab]
  refine (normal_variance hp hab).trans_lt ?_
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hab.le) h 2]

theorem total_variance (hp : p.σ=5) (hab : a < b) (h : b-a ≤ 8.30 ∨ 6.45 ≤ a) :
    Outer.Debit.Source.variance p a b < 5.75 := by
  rcases h with h|h
  · exact small_variance hp hab h
  exact (late_variance hp h hab).1.trans (late_variance hp h hab).2
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentCompletion 0d911ac2a6c9891e152472dd1342af6119dc9102bd94e23afd0a3c90af2634a5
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

open Local.Low Outer Outer.Debit Outer.Debit.Late

def CompleteArc (p : Parameters) (T : ℝ → ℝ) (a ℓ r : ℝ) :=
  let F := inverseBranch (R (p.fit T)) a
  ∀ x ∈ Icc ℓ r, Opt 0.04 (R (p.fit T)) x (F x) ∧ F x ∈ basin (R (p.fit T)) a

def CurvatureRange (h f : ℝ → ℝ) (ℓ r : ℝ) :=
  ∀ x ∈ Icc ℓ r, deriv (deriv (R h)) (f x)/2 ∈ Icc (0.92068:ℝ) 1.855

structure BranchResult (p : Parameters) (h f : ℝ → ℝ) (ℓ r : ℝ) : Prop where
  slope : ∀ x ∈ Icc ℓ r, deriv f x ∈ Ioo (0.021:ℝ) 0.04164
  globalSlope : ∀ x ∈ Icc ℓ r, deriv f x ∈ Ioo (0.021:ℝ) 0.042
  width : f r - f ℓ < 0.498
  diameter : Metric.diam (f '' Icc ℓ r) < 0.498
  risk : ∀ x ∈ Icc ℓ r, R h (f x) < 0.283
  variance : Source.variance p ℓ r < 5.75
  translated : signalVar p f ℓ r < 0.0102

theorem slope_from_bounds (he : (0.04+x)*t=0.04) (hx : x ∈ Icc (0.92068:ℝ) 1.855) :
    t ∈ Ioo (0.021:ℝ) 0.04164 := by
  have hp : 0 < 0.04+x := by linarith only [hx.1]
  have ht : t = 0.04/(0.04+x) := (eq_div_iff hp.ne').mpr (by rwa [mul_comm])
  exact ⟨slope_lower ht hp (Or.inr (Or.inr (Or.inl hx.2))),
    (slope_steps ht).2.2.2.2.2 hx.1⟩

theorem bounded_arc (ht : T ∈ p.canonical) (ha : CompleteArc p T a ℓ r)
    (hb : CurvatureRange (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r) :
    let F := inverseBranch (R (p.fit T)) a
    Branch F ℓ r ∧ ∀ x ∈ Icc ℓ r, deriv F x ∈ Ioo (0.021:ℝ) 0.04164 := by
  have hd (x : ℝ) (hx : x ∈ Icc ℓ r) := physical_branch ht (ha x hx).2 (ha x hx).1
  have hs (x : ℝ) (hx : x ∈ Icc ℓ r) :=
    slope_from_bounds (hd x hx).2.2.2 (hb x hx)
  refine ⟨⟨fun x hx => (hd x hx).2.1.continuousAt.continuousWithinAt,fun x hx => ?_⟩,hs⟩
  have hh := Ioo_subset_Icc_self hx
  exact ⟨(hd x hh).2.1.differentiableAt,(hd x hh).2.2.1.le,
    (hs x hh).2.le.trans (by norm_num)⟩

theorem arc_motion (hf : Branch f ℓ r) :
    MonotoneOn f (Icc ℓ r) := by
  intro x hx y hy hxy
  exact sub_nonneg.mp (hf.difference hx.1 hy.2 hxy).1

theorem arc_diameter (hf : Branch f ℓ r) (hr : ℓ < r) :
    Metric.diam (f '' Icc ℓ r) ≤ f r-f ℓ := by
  have h := arc_motion hf
  have hl := left_mem_Icc.mpr hr.le
  have hu := right_mem_Icc.mpr hr.le
  apply Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr (h hl hu hr.le))
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [h hl hx hx.1,h hx hu hx.2,h hl hy hy.1,h hy hu hy.2]

theorem branch_risk (ht : T ∈ p.canonical) (hf : Branch f ℓ r)
    (ho : ∀ x ∈ Icc ℓ r, Opt 0.04 (R (p.fit T)) x (f x))
    (ha : a ∈ Icc ℓ r) (he : f a = a) (hc : R (p.fit T) a < 0.22)
    (hl : a-ℓ ≤ 6.1) (hr : r-a ≤ 5.75) (hx : x ∈ Icc ℓ r) :
    R (p.fit T) (f x) < 0.283 := by
  have hd (z : ℝ) (hz : z ∈ Ioo ℓ r) :
      HasDerivAt (R (p.fit T)) (0.08*(z-f z)) (f z) := by
    have hi := ((actual ht).diff (f z)).hasDerivAt
    have he' := Wits.stationary (ho z (Ioo_subset_Icc_self hz)) hi
    convert hi using 1
    linarith only [he']
  have hb := row_integral (arc_motion hf) hf.continuous (actual ht).diff.continuous
    (fun z hz => (hf.derivs z hz).1) hd (fun z hz => (hf.derivs z hz).2) ha he hx
  have hq : |x-a| ≤ 6.1 := abs_le.mpr ⟨by linarith only [hx.1,hl],by linarith only [hx.2,hr]⟩
  exact ((center_risks hb).2.2.1 hc hq).trans (center_risks hb).2.2.2

theorem complete_branch (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : CompleteArc p T a ℓ r)
    (hb : CurvatureRange (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r)
    (hx : a ∈ Ioo ℓ r) (he : inverseBranch (R (p.fit T)) a a = a)
    (hc : R (p.fit T) a < 0.22) (hl : a-ℓ ≤ 6.1) (hr : r-a ≤ 5.75)
    (hq : r-ℓ ≤ 8.30 ∨ 6.45 ≤ ℓ) :
    BranchResult p (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r := by
  let f := inverseBranch (R (p.fit T)) a
  have h := hx.1.trans hx.2
  obtain ⟨hf,hs⟩ := bounded_arc ht ha hb
  have hw : f r-f ℓ < 0.498 := by
    linarith only [(hf.difference le_rfl le_rfl h.le).2,hl,hr]
  have hv := total_variance hp h hq
  exact ⟨hs,fun x hh => ⟨(hs x hh).1,(hs x hh).2.trans (by norm_num)⟩,
    hw,(arc_diameter hf h).trans_lt hw,
    fun _ hh => branch_risk ht hf (fun z hz => (ha z hz).1)
      (Ioo_subset_Icc_self hx) he hc hl hr hh,hv,
    signal_variance p h hf (fun x hh => (hs x (Ioo_subset_Icc_self hh)).1.le) hv⟩
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectRaw 1895d13f8521363d93d805d7344309375a6b5b56c955226451bdbae9dc7811b8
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

open Geo TableBound

structure Spec where
  n : ℕ
  m : ℕ
  jump : ℕ
  dist : ℕ
  shift : ℕ

def enter : Spec := ⟨23,42,4200,4200,3800⟩
def leave (k : ℕ) : Spec := ⟨865,135,4200+50*k,4748+50*k,4748+50*k⟩
def step (i : ℕ) : ℝ := i/1000
def multiplier (e : Spec) (x : ℝ) :=
  e.n * exp (step e.dist*(x-step e.shift/2))
def target (e : Spec) (x : ℝ) :=
  step e.jump * multiplier e x / (multiplier e x + e.m)

def massLo (e : Spec) (i : ℕ) :=
  e.n * halvePow (expScale+10000*e.dist*(2*i)-10000*e.dist*e.shift) repeats
def targetLo (e : Spec) (i : ℕ) :=
  prec * e.jump * massLo e i / (1000 * (massLo e i + e.m*expScale))
def clippedLo (a i : ℕ) :=
  a - ((1000*prec - i*a)^2 / (734*i*prec) + 1)
def rowLo (e : Spec) (i : ℕ) :=
  bellLower (100*(i+1)) * (clippedLo (targetLo e i) i)^2

def rowSum (e : Spec) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rowSum e i n + rowLo e (i+n)
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectTarget d7d50c221a2249cd6f19eb599ce7eddc911192ec58cfe774382470c0e0f937ff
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

open Geo TableBound

theorem step_nonneg (i : ℕ) : 0 ≤ step i := by unfold step; positivity

theorem multiplier_nonneg (e : Spec) (x : ℝ) : 0 ≤ multiplier e x := by
  unfold multiplier; positivity

theorem target_nonneg (e : Spec) (x : ℝ) : 0 ≤ target e x := by
  unfold target step multiplier; positivity

theorem target_mono {e : Spec} (hm : 0 < e.m) : Monotone (target e) := by
  intro x y h
  have h0 := multiplier_nonneg e x
  have h1 := multiplier_nonneg e y
  have h2 : multiplier e x ≤ multiplier e y := by
    unfold multiplier
    have := step_nonneg e.dist
    gcongr
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (step_nonneg e.jump))
    (Nat.cast_nonneg (α:=ℝ) e.m)
  rw [target,target,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h3]

theorem massLo_le (e : Spec) (i : ℕ) : (massLo e i : ℝ) / expScale ≤ multiplier e (step i) := by
  unfold massLo multiplier
  rw [Nat.cast_mul,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (power_down _ _).trans
  by_cases h : 10000*e.dist*e.shift ≤ expScale+10000*e.dist*(2*i)
  · apply repeated_exp (by positivity)
    rw [Nat.cast_sub h]
    unfold step expScale unit repeats
    push_cast
    ring
  rw [Nat.sub_eq_zero_of_le (lt_of_not_ge h).le,Nat.cast_zero,zero_div,zero_pow (by positivity)]
  exact (Real.exp_pos _).le

theorem targetLo_le {e : Spec} (hm : 0 < e.m) (i : ℕ) :
    (targetLo e i : ℝ) ≤ prec*target e (step i) := by
  have hp := expScale_pos
  have hr := expScale_real
  have ha := massLo_le e i
  rw [div_le_iff₀ hr] at ha
  apply (down_ratio _ _ (by positivity : 0 < 1000*(massLo e i + e.m*expScale))).trans
  have h₀ := multiplier_nonneg e (step i)
  rw [target,step,← mul_div_assoc]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ (prec:ℝ)*e.jump*e.m)
  linarith only [h]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentScan c36c0581d085dbea723a637e4164c596a8580eea2571cdfb8e6f7585bb3c8960
section
namespace Wits.Gaussian.V14.Adjacent
def scan (g m inc fall : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | n+1, i, mass, phi, decay, acc =>
    let a := 1000000000000000 * g * mass / (1000*(mass+m))
    let loss := 1000000000000000000-i*a
    let b := a - (loss*loss/(734000000000000000*i)+1)
    scan g m inc fall n (i+1) (mass*inc/21474836480000000000)
      (phi*decay/21474836480000000000) (decay*fall/21474836480000000000) (acc+phi*(b*b))
end Wits.Gaussian.V14.Adjacent

end

-- V14AdjacentRectScore 37b6897a063d24e2abf892c8725241d36c1bf7a429524482924af574e7d28593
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

open Geo TableBound

def increment (e : Spec) := halvePow (expScale+20000*e.dist) repeats
def fall := halvePow (expScale-20000) repeats
def decayStart (i : ℕ) := halvePow (expScale-10000*(2*i+3)) repeats
def score (e : Spec) (i n : ℕ) := scan e.jump (e.m*expScale) (increment e) fall n i
  (massLo e i) (bellLower (100*(i+1))) (decayStart i) 0

def decay (i : ℕ) : ℝ := exp (-((2*(i:ℝ)+3)/2000000))

theorem inc_bound (e : Spec) :
    (increment e:ℝ)/expScale ≤ exp (step e.dist/1000) := by
  apply (power_down _ _).trans
  apply repeated_exp (by positivity)
  unfold step expScale unit repeats
  push_cast
  ring

theorem fall_bound : (fall:ℝ)/expScale ≤ exp (-(1/1000000)) := by
  apply (power_down _ _).trans
  apply repeated_exp (by positivity)
  norm_num [expScale,unit,repeats]

theorem start_bound (i : ℕ) : (decayStart i:ℝ)/expScale ≤ decay i := by
  apply (power_down _ _).trans
  by_cases h : 10000*(2*i+3) ≤ expScale
  · unfold decay
    apply repeated_exp (div_nonneg (Nat.cast_nonneg _) expScale_real.le)
    rw [Nat.cast_sub h]
    unfold expScale unit repeats
    push_cast
    ring
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,zero_div,zero_pow (by positivity)]
  exact (Real.exp_pos _).le

theorem step_density (i : ℕ) : bell (step (i+1)) * decay i = bell (step (i+1+1)) := by
  rw [bell_eq,bell_eq,Quad.shape,Quad.shape,decay,mul_assoc,← Real.exp_add]
  unfold step
  push_cast
  ring_nf

theorem step_decrease (i : ℕ) : decay i * exp (-(1/1000000)) = decay (i+1) := by
  rw [decay,decay,← Real.exp_add]
  push_cast
  ring_nf

theorem step_mass (e : Spec) (i : ℕ) : multiplier e (step i)*exp (step e.dist/1000) =
    multiplier e (step (i+1)) := by
  rw [multiplier,multiplier,mul_assoc,← Real.exp_add]
  unfold step
  push_cast
  ring_nf
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectCheckIn b5b0e519ae0f2c6aeddd3705c7acea2f42c6b4b547044102f36968f401750a87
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rect_check_in :
    24232 * 1000 * TableBound.prec^3 < score enter 1900 3100 * 100000 := by decide +kernel
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectCheck0 6501dd098abd0438643587209ff187b55333be46cb22dfacf0d46b6b486c9b47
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rect_check_0 :
    22542 * 1000 * TableBound.prec^3 < score (leave 0) 600 3600 * 100000 := by decide +kernel
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectCheck1 0f02cae1ca5909fa62179ef69d7b427853cd33d58ac38260d76bd918d6e44177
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rect_check_1 :
    22542 * 1000 * TableBound.prec^3 < score (leave 1) 600 3600 * 100000 := by decide +kernel
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectCheck2 e6d4fea92b5a1fe256c529a8acae23cd6b4c843ac9814f610f8871d288687acf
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rect_check_2 :
    22542 * 1000 * TableBound.prec^3 < score (leave 2) 600 3600 * 100000 := by decide +kernel
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectCheck3 86a3158fe8fd6099e0f1fc5befe1121b8f73e4198fe11ff4404fc85622fe5626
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rect_check_3 :
    22542 * 1000 * TableBound.prec^3 < score (leave 3) 600 3600 * 100000 := by decide +kernel
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectCheck4 32b5406c6c7e68cbd0e52535151927b48f8793fcceb78b8a7e1f156d4530038f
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rect_check_4 :
    22542 * 1000 * TableBound.prec^3 < score (leave 4) 600 3600 * 100000 := by decide +kernel
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectCheck5 221fb189b2151fc20ba3e4993335e06c21bd2e62da8b6da10fcf4c9946dfb94b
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rect_check_5 :
    22542 * 1000 * TableBound.prec^3 < score (leave 5) 600 3600 * 100000 := by decide +kernel
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectCheck6 19e99ed9e128a25c920bbdf7b32fa7209f69ed1bcca2d245c6be4cf9f926d812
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rect_check_6 :
    22542 * 1000 * TableBound.prec^3 < score (leave 6) 600 3600 * 100000 := by decide +kernel
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectCheck7 8af3245334545d734d11598bc9d9b5583f7b45b3a9d69017b06a1cff1a759cdd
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rect_check_7 :
    22542 * 1000 * TableBound.prec^3 < score (leave 7) 600 3600 * 100000 := by decide +kernel
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectInvariant b4c990d3c5378c06ed8738a6db3fedaadd97c9ecd7d981035d23ef6c81428721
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

open Geo TableBound

structure Good (e : Spec) (i m p d : ℕ) : Prop where
  mass : (m:ℝ)/expScale ≤ multiplier e (step i)
  height : (p:ℝ) ≤ prec * bell (step (i+1))
  ratio : (d:ℝ)/expScale ≤ decay i

theorem initial_good (e : Spec) (i : ℕ) :
    Good e i (massLo e i) (bellLower (100*(i+1))) (decayStart i) := by
  refine ⟨massLo_le e i,?_,start_bound i⟩
  have he : point (100*(i+1)) = step (i+1) := by unfold point unit step; push_cast; ring
  rw [← he]
  exact (bell_bounds _).1

theorem shifted_nat {i j : ℕ} (hx : (i:ℝ) ≤ x) (hy : (j:ℝ)/expScale ≤ y) :
    ((i*j/expScale:ℕ):ℝ) ≤ x*y := by
  apply (down_ratio (i*j) _ expScale_pos).trans
  rw [Nat.cast_mul,mul_div_assoc]
  exact mul_le_mul hx hy (by positivity) ((Nat.cast_nonneg _).trans hx)

theorem shifted_mass {i j : ℕ} (hx : (i:ℝ)/expScale ≤ x) (hy : (j:ℝ)/expScale ≤ y) :
    ((i*j/expScale:ℕ):ℝ)/expScale ≤ x*y := by
  rw [div_le_iff₀ expScale_real] at hx ⊢
  exact (shifted_nat hx hy).trans_eq (by ring)

theorem Good.next {e : Spec} {i m p d : ℕ} (h : Good e i m p d) :
    Good e (i+1) (m*increment e/expScale) (p*d/expScale) (d*fall/expScale) := by
  refine ⟨(shifted_mass h.mass (inc_bound _)).trans_eq (step_mass ..),?_,
    (shifted_mass h.ratio fall_bound).trans_eq (step_decrease ..)⟩
  exact (shifted_nat h.height h.ratio).trans_eq (by rw [mul_assoc,step_density])

def lowerA (e : Spec) (m : ℕ) := prec * e.jump * m / (1000 * (m + e.m*expScale))

theorem lowerA_bound {e : Spec} {i m p d : ℕ} (hm : 0 < e.m) (h : Good e i m p d) :
    (lowerA e m:ℝ) ≤ prec*target e (step i) := by
  have hp := expScale_pos
  have hr := expScale_real
  have ha := (div_le_iff₀ hr).mp h.mass
  apply (down_ratio _ _ (by positivity : 0 < 1000*(m + e.m*expScale))).trans
  have h₀ := multiplier_nonneg e (step i)
  rw [target,step,← mul_div_assoc]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' := mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ (prec:ℝ)*e.jump*e.m)
  linarith only [h']
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentPrefix 80c5d471fc2a66fe3310864a175632cb8f631d56fb69ea4c4c1cfc6c95a71d87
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

def prefixMass (μ : Measure ℝ) (u r : ℝ) := ∫ x in Iio u, Wits.Gaussian.W (u-r) x ∂μ
def prefixGap (μ : Measure ℝ) (u r : ℝ) :=
  ∫ x in Iio u, (u-x)*Wits.Gaussian.W (u-r) x ∂μ
def suffixUnit (μ : Measure ℝ) (u r : ℝ) := μ.real (Ici u)*Wits.Gaussian.W (u-r) u
def traceAverage (μ : Measure ℝ) (u r : ℝ) :=
  prefixGap μ u r / (suffixUnit μ u r + prefixMass μ u r)

theorem kernel_rel (u x r : ℝ) :
    Wits.Gaussian.W (u-r) x = exp (-r*(x-u)-(x-u)^2/2)*Wits.Gaussian.W (u-r) u := by
  unfold Wits.Gaussian.W
  rw [← Real.exp_add]
  congr 1
  ring

theorem gap_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (u y : ℝ) :
    Integrable (fun x => (u-x)*Wits.Gaussian.W y x) μ := by
  simp_rw [sub_mul]
  exact ((Zint μ y).const_mul u).sub (Mint μ y)

theorem prefix_nonneg (μ : Measure ℝ) (u r : ℝ) :
    0 ≤ prefixMass μ u r ∧ 0 ≤ prefixGap μ u r := by
  constructor
  · exact integral_nonneg fun _ => (Wpos _ _).le
  exact setIntegral_nonneg measurableSet_Iio fun x hx =>
    mul_nonneg (sub_nonneg.mpr (le_of_lt hx)) (Wpos _ _).le

omit [IsProbabilityMeasure μ] in
theorem prefix_average (ht : 0 < μ.real (Ici u)) (r : ℝ) :
    0 ≤ traceAverage μ u r ∧
    traceAverage μ u r*(suffixUnit μ u r + prefixMass μ u r) = prefixGap μ u r := by
  obtain ⟨hm,hg⟩ := prefix_nonneg μ u r
  have hd : 0 < suffixUnit μ u r + prefixMass μ u r :=
    add_pos_of_pos_of_nonneg (mul_pos ht (Wpos _ _)) hm
  exact ⟨div_nonneg hg hd.le,div_mul_cancel₀ _ hd.ne'⟩

theorem suffix_integral (hr : 0 < r) (ht : 0 < μ.real (Ici u))
    (hb : b = traceFloor (traceAverage μ u r) r) (hp : 0 < b) :
    (∫ x in Ici u, (x-u+b)*Wits.Gaussian.W (u-r) x ∂μ) ≤ traceAverage μ u r*suffixUnit μ u r := by
  have ha := (prefix_average ht r).1
  have h (x : ℝ) (hx : u ≤ x) :
      (x-u+b)*Wits.Gaussian.W (u-r) x ≤ traceAverage μ u r*Wits.Gaussian.W (u-r) u := by
    have hn : traceFloor (traceAverage μ u r) r ≠ 0 := by rw [← hb];exact hp.ne'
    rw [kernel_rel u x r,← mul_assoc,hb]
    exact mul_le_mul_of_nonneg_right ((trace_sup hr ha (sub_nonneg.mpr hx)).resolve_right hn)
      (Wpos _ _).le
  have hi : Integrable (fun x => (x-u+b)*Wits.Gaussian.W (u-r) x) μ := by
    simp_rw [add_mul,sub_mul]
    exact ((Mint μ _).sub ((Zint μ _).const_mul _)).add ((Zint μ _).const_mul _)
  apply le_trans (setIntegral_mono_on hi.integrableOn (integrable_const _)
    measurableSet_Ici (fun x hx => h x hx))
  rw [setIntegral_const,smul_eq_mul,suffixUnit]
  exact le_of_eq (by ring)
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentTracePoint 3461a4dc45df4fc64f0768ab24dc844d645caeadd964b1eb4fb59e3456420530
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

theorem traceFloor_le (ha : 0 ≤ A) (hr : 0 < r) : traceFloor A r ≤ A :=
  max_le (sub_le_self _ (by positivity)) ha

theorem traceFloor_mono (ha : 0 ≤ A) (hab : A ≤ B) (hr : 0 < r) (hrs : r ≤ s) :
    traceFloor A r ≤ traceFloor B s := by
  apply max_le_max _ le_rfl
  apply sub_le_sub hab
  refine div_le_div₀ (sq_nonneg _) ?_ (by positivity) (by gcongr)
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le_max (sub_le_sub le_rfl (mul_le_mul hrs hab ha (hr.le.trans hrs))) le_rfl

theorem trace_point (hr : 0 < r) (ht : 0 < μ.real (Ici u)) :
    traceFloor (traceAverage μ u r) r ≤ max (u-post μ (u-r)) 0 := by
  let b := traceFloor (traceAverage μ u r) r
  rcases le_or_gt b 0 with hb|hb
  · exact hb.trans (le_max_right _ _)
  apply le_trans _ (le_max_left _ _)
  change b ≤ u - post μ (u-r)
  obtain ⟨ha,he⟩ := prefix_average ht r
  have hs := suffix_integral hr ht (show b = _ from rfl) hb
  have hm := mul_le_mul_of_nonneg_right (traceFloor_le ha hr) (prefix_nonneg μ u r).1
  have hi : Integrable (fun x => (x-u+b)*Wits.Gaussian.W (u-r) x) μ := by
    simp_rw [add_mul,sub_mul]
    exact ((Mint μ _).sub ((Zint μ _).const_mul _)).add ((Zint μ _).const_mul _)
  have hp : (∫ x in Iio u, (x-u+b)*Wits.Gaussian.W (u-r) x ∂μ) =
      b*prefixMass μ u r-prefixGap μ u r := by
    rw [prefixMass,prefixGap,← integral_const_mul,← integral_sub
      ((Zint μ _).const_mul b).integrableOn (gap_integrable μ u _).integrableOn]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have h0 : (∫ x, (x-u+b)*Wits.Gaussian.W (u-r) x ∂μ) ≤ 0 := by
    rw [← integral_add_compl measurableSet_Iio hi,compl_Iio,hp]
    change b*prefixMass μ u r ≤ _ at hm
    linarith only [hm,hs,he]
  have h1 : (∫ x, (x-u+b)*Wits.Gaussian.W (u-r) x ∂μ) =
      Wits.Gaussian.M μ (u-r)-(u-b)*Z μ (u-r) := by
    rw [Wits.Gaussian.M,Z,← integral_const_mul,← integral_sub (Mint μ _) ((Zint μ _).const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [h1] at h0
  rw [le_sub_comm,post,div_le_iff₀ (Zpos _ _)]
  exact sub_nonpos.mp h0
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectFloor 3c271ecf2c0d2743644aecf472709d5cb5f309e5aaecb778090dad7c4387b2e9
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

open Geo TableBound

theorem scale_pos : 0 < (prec:ℝ) := by norm_num [prec]

theorem debit_lower (n i : ℕ) (hi : 0 < i) :
    (clippedLo n i : ℝ) ≤ prec*traceFloor (n/prec) (step i) := by
  have hp : 0 < prec := by decide
  have hr := scale_pos
  have ht : 0 < step i := by unfold step; positivity
  have hs := up_ratio ((1000*prec-i*n)^2) _ (by positivity : 0 < 734*i*prec)
  let k := 1000*prec-i*n
  let t := natUp (k^2) (734*i*prec)
  have he : (k:ℝ) = 1000*prec*max (1-step i*(n/prec)) 0 := by
    unfold step k
    rw [mul_max_of_nonneg _ _ (show 0 ≤ 1000*(prec:ℝ) by positivity),mul_zero]
    rw [show (1000:ℝ)*prec*(1-↑i/1000*(n/prec))=1000*prec-i*n by field_simp]
    by_cases h : i*n ≤ 1000*prec
    · have h' : (i:ℝ)*n ≤ 1000*prec := by exact_mod_cast h
      rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr h')]
      push_cast
      rfl
    have h' : 1000*(prec:ℝ) ≤ i*n := by exact_mod_cast (le_of_not_ge h)
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,max_eq_right (sub_nonpos.mpr h')]
  change ((n-t:ℕ):ℝ) ≤ _
  by_cases h : t ≤ n
  · rw [Nat.cast_sub h]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) hr.le)
    rw [mul_sub,mul_div_cancel₀ _ hr.ne']
    apply sub_le_sub le_rfl
    apply le_trans _ hs
    change _ ≤ ((k^2:ℕ):ℝ)/(↑(734*i*prec:ℕ))
    push_cast
    rw [he]
    unfold step
    exact le_of_eq (by field_simp; ring)
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
  exact mul_nonneg hr.le (le_max_right _ _)

theorem row_lower {e : Spec} (hm : 0 < e.m) {i : ℕ} (hi : 0 < i)
    (hx : x ∈ Icc (step i) (step (i+1))) :
    (rowLo e i:ℝ) ≤ prec^3 * (bell x * traceFloor (target e x) x ^ 2) := by
  have hp := scale_pos
  have hs : 0 < step i := by unfold step; positivity
  have hl : (targetLo e i:ℝ)/prec ≤ target e x :=
    ((div_le_iff₀ hp).mpr ((targetLo_le hm i).trans_eq (mul_comm _ _))).trans (target_mono hm hx.1)
  have h1 := (debit_lower (targetLo e i) i hi).trans (mul_le_mul_of_nonneg_left
    (traceFloor_mono (by positivity) hl hs hx.1) hp.le)
  have h2 : x ≤ point (100*(i+1)) := by
    apply hx.2.trans_eq
    unfold step point unit
    push_cast
    ring
  have h3 := (bell_bounds (100*(i+1))).1.trans (mul_le_mul_of_nonneg_left
    (bell_order (hs.le.trans hx.1) h2) hp.le)
  unfold rowLo
  push_cast
  exact (mul_le_mul h3 (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)
    ((Nat.cast_nonneg _).trans h3)).trans_eq (by ring)
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectBridge 2ea31222b0d3c87c11c49384ef365c500e548f15d897e9bd953faed69fdd5096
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

open Geo TableBound

def lowerCell (e : Spec) (i m p : ℕ) := p * (clippedLo (lowerA e m) i)^2
def integrand (e : Spec) (x : ℝ) := bell x * traceFloor (target e x) x ^ 2

theorem Good.debit {e : Spec} {i m p d : ℕ} (hm : 0 < e.m) (hi : 0 < i)
    (h : Good e i m p d) (hx : x ∈ Icc (step i) (step (i+1))) :
    (lowerCell e i m p : ℝ) ≤ prec^3*integrand e x := by
  have hp := scale_pos
  have hs : 0 < step i := by unfold step; positivity
  have hl : (lowerA e m:ℝ)/prec ≤ target e x :=
    ((div_le_iff₀ hp).mpr ((lowerA_bound hm h).trans_eq (mul_comm _ _))).trans (target_mono hm hx.1)
  have h1 := (debit_lower (lowerA e m) i hi).trans (mul_le_mul_of_nonneg_left
    (traceFloor_mono (by positivity) hl hs hx.1) hp.le)
  have h3 := h.height.trans (mul_le_mul_of_nonneg_left
    (bell_order (hs.le.trans hx.1) hx.2) hp.le)
  unfold lowerCell integrand
  push_cast
  exact (mul_le_mul h3 (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)
    ((Nat.cast_nonneg _).trans h3)).trans_eq (by ring)

theorem target_continuous {e : Spec} (hm : 0 < e.m) : Continuous (target e) := by
  have hp (x : ℝ) : multiplier e x + e.m ≠ 0 :=
    (add_pos_of_nonneg_of_pos (multiplier_nonneg _ _) (by positivity)).ne'
  have h : Continuous (multiplier e) := by unfold multiplier; fun_prop
  unfold target
  fun_prop (disch := exact hp)

theorem integrand_int {e : Spec} (hm : 0 < e.m) (ha : 0 < a) (hb : a ≤ b) :
    IntervalIntegrable (integrand e) volume a b := by
  have h := target_continuous hm
  have hc : Continuous bell := by unfold bell gaussianPDFReal; fun_prop
  have h0 : ∀ r ∈ Icc a b, 0.734*r ≠ 0 := fun r hr => by nlinarith [hr.1]
  apply ContinuousOn.intervalIntegrable_of_Icc hb
  unfold integrand traceFloor
  fun_prop (disch := exact h0)

theorem step_le {i j : ℕ} (h : i ≤ j) : step i ≤ step j := by unfold step;gcongr

theorem cell_bound {e : Spec} {i m p d : ℕ} (hm : 0 < e.m) (hi : 0 < i)
    (h : Good e i m p d) :
    (lowerCell e i m p:ℝ) ≤
      1000*prec^3*∫ x in step i..step (i+1), integrand e x := by
  have hs : 0 < step i := by unfold step; positivity
  have hu := step_le (Nat.le_succ i)
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hu
    (intervalIntegrable_const) ((integrand_int hm hs hu).const_mul ((prec:ℝ)^3))
    (fun _ hx => h.debit hm hi hx)
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    show step (i+1)-step i=1/1000 by unfold step; push_cast; ring] at hh
  linarith only [hh]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentRectIntegral 7aac6b2e45385971cc53fcf7d45ed03359d551499d4e0eee483daecafec46685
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

open Geo TableBound

theorem scan_step (e : Spec) (n i m p d acc : ℕ) :
    scan e.jump (e.m*expScale) (increment e) fall (n+1) i m p d acc =
    scan e.jump (e.m*expScale) (increment e) fall n (i+1)
      (m*increment e/expScale) (p*d/expScale) (d*fall/expScale)
      (acc+lowerCell e i m p) := by
  rw [scan]
  unfold lowerCell clippedLo lowerA
  rw [mul_right_comm 734 i prec,pow_two,pow_two]
  rfl

theorem scan_bound {e : Spec} (hm : 0 < e.m) (n i m p d acc : ℕ)
    (hi : 0 < i) (h : Good e i m p d) :
    (scan e.jump (e.m*expScale) (increment e) fall n i m p d acc:ℝ) ≤
      acc + 1000*prec^3*∫ x in step i..step (i+n), integrand e x := by
  induction n generalizing i m p d acc with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan_step]
    apply le_trans (ih _ _ _ _ _ (Nat.succ_pos i) h.next)
    have hs : 0 < step i := by unfold step; positivity
    have hu := step_le (Nat.le_succ i)
    have hv := step_le (Nat.le_add_right (i+1) n)
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (integrand_int hm hs hu) (integrand_int hm (hs.trans_le hu) hv)
    rw [Nat.cast_add,show i+n.succ=i+1+n by omega,← hh]
    linarith only [cell_bound hm hi h]

theorem score_sound {e : Spec} {n i j : ℕ}
    (hm : 0 < e.m) (hi : 0 < i)
    (hh : j*1000*prec^3 < score e i n * 100000) :
    (j:ℝ)/100000 < ∫ x in step i..step (i+n), integrand e x := by
  have h := scan_bound hm n i _ _ _ 0 hi (initial_good e i)
  change (score e i n : ℝ) ≤ (↑(0:ℕ):ℝ) + _ at h
  rw [Nat.cast_zero,zero_add] at h
  have h' : (j:ℝ)*1000*prec^3 < score e i n * (100000:ℝ) := by exact_mod_cast hh
  have hp := scale_pos
  apply (mul_lt_mul_iff_of_pos_left (by positivity : 0 < 1000*(prec:ℝ)^3)).mp
  linarith only [h,h']
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentLikelihood 3eb222e195969fac0661e7195d9c6fa365a4cb53f2ad2dfa8d9d37acfc0912f8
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

def incoming (μ : Measure ℝ) (u r : ℝ) := prefixGap μ u r / suffixUnit μ u r

theorem prefix_moment (hs : ∀ᵐ x ∂μ.restrict (Iio u), G ≤ u-x) (r : ℝ) :
    G*prefixMass μ u r ≤ prefixGap μ u r := by
  rw [prefixMass,prefixGap,← integral_const_mul]
  apply integral_mono_ae ((Zint μ _).const_mul _).integrableOn (gap_integrable μ u _).integrableOn
  filter_upwards [hs] with x hx
  exact mul_le_mul_of_nonneg_right hx (Wpos _ _).le

theorem incoming_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] (u r : ℝ) :
    Integrable (fun x => (u-x)*exp ((u-x)*r-(u-x)^2/2)) μ ∧
    incoming μ u r =
      (∫ x in Iio u, (u-x)*exp ((u-x)*r-(u-x)^2/2) ∂μ)/μ.real (Ici u) := by
  have he : (fun x => (u-x)*exp ((u-x)*r-(u-x)^2/2)) =
      fun x => (u-x)*Wits.Gaussian.W (u-r) x / Wits.Gaussian.W (u-r) u := by
    ext x
    rw [kernel_rel u x r,← mul_assoc,mul_div_cancel_right₀ _ (Wpos _ _).ne',
      show (u-x)*r-(u-x)^2/2 = -r*(x-u)-(x-u)^2/2 by ring]
  rw [he]
  refine ⟨(gap_integrable μ _ _).div_const _,?_⟩
  rw [integral_div,div_div,incoming,suffixUnit,prefixGap]
  ring

theorem incoming_mono (hs : ∀ᵐ x ∂μ.restrict (Iio u), G ≤ u-x) (h : r ≤ s) :
    incoming μ u r * exp (G*(s-r)) ≤ incoming μ u s := by
  rw [(incoming_integral μ u r).2,(incoming_integral μ u s).2,div_mul_eq_mul_div,
    ← integral_mul_const]
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  apply integral_mono_ae (((incoming_integral μ u r).1.mul_const _).integrableOn)
    (incoming_integral μ u s).1.integrableOn
  filter_upwards [hs,ae_restrict_mem measurableSet_Iio] with x hx hx'
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (le_of_lt hx'))
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr h)])

theorem incoming_floor (hs : ∀ᵐ x ∂μ.restrict (Iio u), G ≤ u-x)
    (ht : 0 < μ.real (Ici u)) (hg : 0 < G) (hu : 0 ≤ U) (hh : U ≤ incoming μ u r) :
    G*U/(G+U) ≤ traceAverage μ u r := by
  have hp := prefix_moment hs r
  have hq : 0 < suffixUnit μ u r := mul_pos ht (Wpos _ _)
  have hd := add_pos_of_pos_of_nonneg hq (prefix_nonneg μ u r).1
  have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mp hh) hg.le
  have h₂ := mul_le_mul_of_nonneg_left hp hu
  rw [traceAverage,div_le_div_iff₀ (by positivity) hd]
  linarith only [h₁,h₂]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentIncoming ee890a29ddf4ccaf84909e52c4f4ac0fed76206fe05159564dcd925df65fe378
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

theorem target_enter (r : ℝ) :
    target enter r = 4.2*(2.3*exp (4.2*(r-1.9)))/(4.2 + 2.3*exp (4.2*(r-1.9))) := by
  have h : target enter r = 4.2*(23*exp (4.2*(r-1.9)))/(23*exp (4.2*(r-1.9))+42) := by
    norm_num [target,multiplier,enter,step]
  rw [h]
  field_simp
  ring

theorem enter_bound (hs : ∀ᵐ x ∂μ.restrict (Iio u), 4.2 ≤ u-x)
    (ht : 0 < μ.real (Ici u)) (hu : 2.3 ≤ incoming μ u 1.9)
    (hr : 1.9 ≤ r) : target enter r ≤ traceAverage μ u r := by
  rw [target_enter]
  apply incoming_floor hs ht (by norm_num) (by positivity)
  exact (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans (incoming_mono hs hr)

theorem exit_mass (hd : 0 < G) (hr : r ≤ G) (hs : G ≤ d) :
    exp (d*(r-d/2))*Wits.Gaussian.W (u-r) u*μ.real (Icc (u-d) (u-G)) ≤ prefixMass μ u r := by
  let A := Icc (u-d) (u-G)
  have he : A ⊆ Iio u := fun x hx => by
    change x < u
    linarith only [hx.2,hd]
  have hi := Zint μ (u-r)
  apply le_trans _ (setIntegral_mono_set hi.integrableOn
    (Filter.Eventually.of_forall (fun _ => (Wpos _ _).le)) (Filter.Eventually.of_forall he))
  rw [mul_comm _ (μ.real _),← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Icc
  intro x hx
  rw [kernel_rel u x r]
  apply mul_le_mul_of_nonneg_right _ (Wpos _ _).le
  apply Real.exp_le_exp.mpr
  linarith only [mul_nonneg (show 0 ≤ x-u+d by linarith only [hx.1])
    (show 0 ≤ d+u-x-2*r by linarith only [hs,hr,hx.2])]

theorem exit_fraction (hs : ∀ᵐ x ∂μ.restrict (Iio u), G ≤ u-x)
    (ht : 0 < μ.real (Ici u)) (hg : 0 < G) (hr : r ≤ G) (hd : G ≤ d)
    (hc : 865*μ.real (Ici u) ≤ 135*μ.real (Icc (u-d) (u-G))) :
    G*(865*exp (d*(r-d/2)))/(865*exp (d*(r-d/2))+135) ≤ traceAverage μ u r := by
  have hh := exit_mass (μ:=μ) (u:=u) hg hr hd
  have hp := prefix_moment hs r
  have hu := Wpos (u-r) u
  have h₁ : 865*exp (d*(r-d/2))*suffixUnit μ u r ≤ 135*prefixMass μ u r := by
    unfold suffixUnit
    linarith only [hh,mul_le_mul_of_nonneg_left hc
      (mul_nonneg (Real.exp_pos (d*(r-d/2))).le hu.le)]
  have hz : 0 < suffixUnit μ u r + prefixMass μ u r :=
    add_pos_of_pos_of_nonneg (mul_pos ht hu) (prefix_nonneg μ u r).1
  rw [traceAverage,div_le_div_iff₀ (by positivity) hz]
  linarith only [mul_le_mul_of_nonneg_left h₁ hg.le,hp,
    mul_le_mul_of_nonneg_left hp (Real.exp_pos (d*(r-d/2))).le]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentObserve fdcd52b7aae962bb83f06272f4f3cd47f99550102e820b6a7115dfdbcd90c82f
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

open TableBound

theorem trace_integral (hi : Integrable (fun x => x^2) μ)
    (hab : a ≤ b) (u : ℝ) :
    (∫ z in a..b, bell z*(u-post μ (u-z))^2) ≤ R (post μ) u := by
  let f := fun z => (u-post μ (u+z))^2
  have h0 := post_cont μ
  have hf : Measurable f := by unfold f; fun_prop
  have h : Integrable f noise :=
    R_integrable h0 (Real.sqrt_nonneg _) (post_growth hi) u
  have href : Integrable (fun z => f (-z)) noise := by
    apply (integrable_map_measure hf.aestronglyMeasurable measurable_neg.aemeasurable).mp
    exact (Remote.reflect_map 1).symm ▸ h
  have hh := setIntegral_le_integral (s:=Ioc a b) href
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  have hm : (∫ z, f (-z) ∂noise) = R (post μ) u := Remote.reflect_int 1 hf
  rw [hm,← integral_indicator measurableSet_Ioc,noise,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)] at hh
  rw [intervalIntegral.integral_of_le hab,← integral_indicator measurableSet_Ioc]
  apply le_trans _ hh
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Ioc a b <;> simp [hz,f,bell,sub_eq_add_neg]

theorem trace_compare (hi : Integrable (fun x => x^2) μ)
    (ht : 0 < μ.real (Ici u)) (ha : 0 < a) (hab : a ≤ b)
    (hA : ∀ r ∈ Icc a b, 0 ≤ g r ∧ g r ≤ traceAverage μ u r)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ z in a..b, bell z * traceFloor (g z) z ^ 2) ≤ R (post μ) u := by
  apply le_trans _ (trace_integral hi hab u)
  have hc : Continuous bell := by unfold bell gaussianPDFReal; fun_prop
  have hf : ContinuousOn (fun z => traceFloor (g z) z) (Icc a b) := by
    unfold traceFloor
    have h0 : ∀ r ∈ Icc a b, 0.734*r ≠ 0 := fun r hr => by nlinarith [hr.1]
    fun_prop (disch := exact h0)
  have h₁ : ContinuousOn (fun z => bell z * traceFloor (g z) z ^ 2) (Icc a b) := by fun_prop
  have h₂ : Continuous (fun z => bell z*(u-post μ (u-z))^2) := by
    have := post_cont μ
    fun_prop
  apply intervalIntegral.integral_mono_on hab (h₁.intervalIntegrable_of_Icc hab)
    (h₂.intervalIntegrable _ _)
  intro z hz
  have hz' := ha.trans_le hz.1
  have h := (traceFloor_mono (hA z hz).1 (hA z hz).2 hz' le_rfl).trans (trace_point hz' ht)
  have h' := h.trans (max_le (le_abs_self _) (abs_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg ..)
  exact (pow_le_pow_left₀ (le_max_right _ _) h' 2).trans_eq (sq_abs _)
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentEntry df4a84ddda492affc7b80af18faf99319030692cdd34523d2b4db3eefe7dc0d7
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

theorem entry_integral :
    0.24232 < ∫ r in (1.9:ℝ)..5, integrand enter r := by
  have hh := score_sound (e:=enter) (by decide) (by decide : 0 < 1900) rect_check_in
  norm_num [step] at hh ⊢
  exact hh

theorem forbidden_prefix (hi : Integrable (fun x => x^2) μ)
    (hs : ∀ᵐ x ∂μ.restrict (Iio u), 4.2 ≤ u-x)
    (ht : 0 < μ.real (Ici u)) (hu : 2.3 ≤ incoming μ u 1.9) :
    0.24232 < R (post μ) u := by
  apply entry_integral.trans_le
  apply trace_compare hi ht (by norm_num) (by norm_num)
  · exact fun _ hr => ⟨target_nonneg _ _,enter_bound hs ht hu hr.1⟩
  exact (target_continuous (by decide : 0 < enter.m)).continuousOn

theorem prefix_estimate (hi : Integrable (fun x => x^2) μ)
    (hs : ∀ᵐ x ∂μ.restrict (Iio u), 4.2 ≤ u-x)
    (ht : 0 < μ.real (Ici u)) (hr : R (post μ) u ≤ 0.24) (hy : -1.9 ≤ y) :
    incoming μ u (-y) ≤ 2.3*exp (-4.2*(y+1.9)) := by
  have h : incoming μ u 1.9 < 2.3 := by
    by_contra! h
    linarith only [forbidden_prefix hi hs ht h,hr]
  have h₁ := (incoming_mono hs (show -y ≤ 1.9 by linarith)).trans h.le
  rw [show -4.2*(y+1.9)=-(4.2*(1.9- -y)) by ring,Real.exp_neg,← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr h₁
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentExit c781da7805ac09a1a349a8052353219fe8d48f129ad1ba8380e1f2596bec70ad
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

theorem exit_numeric (k : ℕ) (hk : k < 8) :
    22542*1000*TableBound.prec^3 < score (leave k) 600 3600 * 100000 := by
  interval_cases k
  · exact rect_check_0
  · exact rect_check_1
  · exact rect_check_2
  · exact rect_check_3
  · exact rect_check_4
  · exact rect_check_5
  · exact rect_check_6
  · exact rect_check_7

theorem exit_integral (k : ℕ) (hk : k < 8) :
    0.22542 < ∫ r in (0.60:ℝ)..4.2, integrand (leave k) r := by
  have hh := score_sound (e:=leave k) (by change 0 < 135;decide) (by decide : 0 < 600)
    (exit_numeric k hk)
  norm_num [step] at hh ⊢
  exact hh

theorem exit_cell (hj : j ∈ Icc (4.2:ℝ) 4.6) :
    ∃ k : ℕ, k < 8 ∧ step (leave k).jump ≤ j ∧ j+0.498 ≤ step (leave k).dist := by
  rcases hj with ⟨hl,hu⟩
  by_cases h0 : j ≤ 4.2+1*0.05
  · refine ⟨0,by decide,?_⟩
    norm_num [leave,step]
    constructor <;> linarith
  by_cases h1 : j ≤ 4.2+2*0.05
  · refine ⟨1,by decide,?_⟩
    norm_num [leave,step]
    constructor <;> linarith
  by_cases h2 : j ≤ 4.2+3*0.05
  · refine ⟨2,by decide,?_⟩
    norm_num [leave,step]
    constructor <;> linarith
  by_cases h3 : j ≤ 4.2+4*0.05
  · refine ⟨3,by decide,?_⟩
    norm_num [leave,step]
    constructor <;> linarith
  by_cases h4 : j ≤ 4.2+5*0.05
  · refine ⟨4,by decide,?_⟩
    norm_num [leave,step]
    constructor <;> linarith
  by_cases h5 : j ≤ 4.2+6*0.05
  · refine ⟨5,by decide,?_⟩
    norm_num [leave,step]
    constructor <;> linarith
  by_cases h6 : j ≤ 4.2+7*0.05
  · refine ⟨6,by decide,?_⟩
    norm_num [leave,step]
    constructor <;> linarith
  refine ⟨7,by decide,?_⟩
  norm_num [leave,step]
  constructor <;> linarith

theorem exit_jump (hi : Integrable (fun x => x^2) μ)
    (hs : ∀ᵐ x ∂μ.restrict (Iio u), j ≤ u-x)
    (ht : 0 < μ.real (Ici u)) (hj : 4.2 ≤ j)
    (hc : 865*μ.real (Ici u) ≤ 135*μ.real (Icc (u-j-0.498) (u-j)))
    (hr : R (post μ) u ≤ 0.22) : 4.6 < j := by
  by_contra! hle
  obtain ⟨k,hk,hg,hd⟩ := exit_cell (j:=j) ⟨hj,hle⟩
  have h1 : 4.2 ≤ step (leave k).jump := by
    unfold step leave
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hh : (∫ z in (0.60:ℝ)..4.2, integrand (leave k) z) ≤ R (post μ) u := by
    apply trace_compare hi ht (by norm_num) (by norm_num)
    · intro z hz
      refine ⟨target_nonneg _ _,?_⟩
      have hgap : ∀ᵐ x ∂μ.restrict (Iio u), step (leave k).jump ≤ u-x :=
        hs.mono fun _ hx => hg.trans hx
      have hmass : 865*μ.real (Ici u) ≤
          135*μ.real (Icc (u-step (leave k).dist) (u-step (leave k).jump)) := by
        exact hc.trans (mul_le_mul_of_nonneg_left (measureReal_mono
          (Icc_subset_Icc (by linarith) (by linarith))) (by norm_num))
      have h := exit_fraction hgap ht (by linarith) (hz.2.trans h1) (by linarith) hmass
      simpa only [target,multiplier,leave,Nat.cast_ofNat] using h
    exact (target_continuous (show 0 < (leave k).m by change 0 < 135; decide)).continuousOn
  linarith only [hr,hh,exit_integral k hk]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentActualJump cc57f0e9b6acaa926c9406f24d6a93bac678b32af1b926b007c8a9472acee519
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

theorem exit_conditions (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hl : Opt 0.04 (R (p.fit T)) ℓ w) (hr : Opt 0.04 (R (p.fit T)) r v)
    (hj : 4.2 ≤ T r-v) (hw : v-w < 0.498) :
    let μ := p.source.map T
    (∀ᵐ x ∂μ.restrict (Iio (T r)), T r-v ≤ T r-x) ∧
    μ.real (Ici (T r)) = Geo.tail p r ∧
    p.source.real (Ioc ℓ r) ≤ μ.real (Icc (T r-(T r-v)-0.498) (T r-(T r-v))) := by
  have ho (x : ℝ) : Opt 0.04 (R (p.fit T)) x (T x) := by
    rw [← hk]
    exact (Remote.canonical_policy ht).opt x
  have h₁ (x : ℝ) (hx : x < r) : T x ≤ v := ordered (by norm_num) hx (ho x) hr
  have h₂ (x : ℝ) (hx : r ≤ x) : T r ≤ T x := by
    rcases hx.eq_or_lt with rfl|hx
    · exact le_rfl
    exact ordered (by norm_num) hx (ho r) (ho x)
  have he : T ⁻¹' Ici (T r) = Ici r := by
    ext x
    exact ⟨fun hx => le_of_not_gt (fun he => by
      have hh : T r ≤ T x := hx
      linarith only [hh,h₁ x he,hj]),h₂ x⟩
  have hi : Ioo ℓ r ⊆ T ⁻¹' Icc (T r-(T r-v)-0.498) (T r-(T r-v)) := by
    intro x hx
    have hm := ordered (by norm_num) hx.1 hl (ho x)
    exact ⟨by linarith only [hw,hm],by linarith only [h₁ x hx.2]⟩
  refine ⟨?_,?_,?_⟩
  · have hs : ∀ᵐ x ∂p.source.map T, x ∈ Iic v ∪ Ici (T r) := by
      apply (ae_map_iff ht.1.sig.aemeasurable (measurableSet_Iic.union measurableSet_Ici)).mpr
      filter_upwards with x
      exact (lt_or_ge x r).imp (h₁ x) (h₂ x)
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem measurableSet_Iio] with x hx hx'
    have hn : x ∉ Ici (T r) := not_le.mpr (mem_Iio.mp hx')
    have hv : x ≤ v := hx.resolve_right hn
    exact sub_le_sub_left hv _
  · change (p.source.map T).real (Ici (T r)) = p.source.real (Ioi r)
    rw [measureReal_congr Ioi_ae_eq_Ici (μ:=p.source)]
    simp only [Measure.real,Measure.map_apply ht.1.sig measurableSet_Ici,he]
  · change p.source.real (Ioc ℓ r) ≤ (p.source.map T).real _
    rw [← measureReal_congr Ioo_ae_eq_Ioc]
    unfold Measure.real
    rw [Measure.map_apply ht.1.sig measurableSet_Icc]
    exact measureReal_mono hi

theorem big_jump (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hl : Opt 0.04 (R (p.fit T)) ℓ w) (hr : Opt 0.04 (R (p.fit T)) r v)
    (hj : 4.2 ≤ T r-v) (hw : v-w < 0.498)
    (hf : 865*Geo.tail p r ≤ 135*p.source.real (Ioc ℓ r))
    (hR : R (p.fit T) (T r) ≤ 0.22) : 4.6 < T r-v := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  obtain ⟨hs,he,hm⟩ := exit_conditions ht hk hl hr hj hw
  refine exit_jump (signal_moment p.source_moment.1 ht.1).2.1 hs ?_ hj ?_ hR
  · rw [he]
    exact Geo.tpos p r
  rw [he]
  exact hf.trans (mul_le_mul_of_nonneg_left hm (by norm_num))

theorem actual_fraction (hp : p.σ=5) (ha : 10 ≤ a) (hL : 1.9 ≤ a-ℓ) (hq : 2.3 ≤ r-a) :
    865*Geo.tail p r ≤ 135*p.source.real (Ioc ℓ r) := by
  have hv := (later_ratios hp hq).1 ha hL
  rw [ratio,show a+(r-a)=r by ring,sub_sub_cancel] at hv
  rw [Geo.span p (by linarith : ℓ ≤ r)]
  linarith only [(div_lt_iff₀ (Geo.tpos p ℓ)).mp hv]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentPrior 6e99dc469b4b0116e9ecae0c59a7eac08a24f77fcbb1d6cddb5c0c19ee6001ee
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

open Local.Low

theorem Strip.int (hs : Strip μ w b) (hc : Continuous f) : Integrable f μ := by
  have hu : BddAbove ((fun x => ‖f x‖) '' Icc (-(2*w)) (2*w)) :=
    isCompact_Icc.bddAbove_image hc.norm.continuousOn
  obtain ⟨M,hM⟩ := hu
  apply (integrable_const M).mono' hc.aestronglyMeasurable
  filter_upwards [hs.size] with u hu
  exact hM ⟨u,abs_le.mp hu,rfl⟩

theorem Strip.density (hs : Strip μ w b) (hm : m = ∫ x, x ∂μ)
    (hv : (∫ x, (x-m)^2 ∂μ) ≤ V) (y : ℝ) :
    exp (-V/2)*Wits.Gaussian.W y m ≤ Z μ y := by
  have hi : Integrable (fun x => x-m) μ := hs.int (by fun_prop)
  have hj : Integrable (fun x => (x-m)^2) μ := hs.int (by fun_prop)
  have hh : (∫ x, (x-y)^2 ∂μ) ≤ V+(m-y)^2 := by
    have h₁ : (∫ x, x-m ∂μ) = 0 := by
      rw [integral_sub (hs.int continuous_id') (integrable_const _),integral_const,
        probReal_univ,one_smul,hm,sub_self]
    have he : (fun x => (x-y)^2) = fun x => (x-m)^2+(2*(m-y))*(x-m)+(m-y)^2 := by ext;ring
    have h2 : Integrable (fun x => (x-m)^2+2*(m-y)*(x-m)) μ := hj.add (hi.const_mul _)
    rw [he,integral_add h2 (integrable_const _),
      integral_add hj (hi.const_mul _),integral_const_mul,h₁,integral_const,probReal_univ,one_smul]
    linarith
  have h := jensen_prior (μ:=μ) (y:=y) (hs.int (by fun_prop))
  rw [Wits.Gaussian.W,← Real.exp_add,← Real.exp_log (Zpos μ y),Real.exp_le_exp]
  linarith only [h,hh]

theorem tilted_ratio (x z u m : ℝ) :
    Wits.Gaussian.W (x+z) u / Wits.Gaussian.W (x+z) m =
      exp ((u-m)*(x-m))*likelihood (u-m) z := by
  rw [Wits.Gaussian.W,Wits.Gaussian.W,likelihood,← Real.exp_sub,← Real.exp_add]
  congr 1
  ring

theorem integrated_ratio (x u m : ℝ) :
    (∫ z, Wits.Gaussian.W (x+z) u/Wits.Gaussian.W (x+z) m ∂noise) = exp ((u-m)*(x-m)) := by
  simp_rw [tilted_ratio]
  rw [integral_const_mul,(tilt_total _).2,mul_one]

theorem Strip.deriv_int (hs : Strip μ w b) (x : ℝ) :
    Integrable (fun z => deriv (post μ) (x+z)) noise := by
  apply (integrable_const (w^2)).mono'
    (((measurable_deriv (post μ)).comp (show Measurable (fun z : ℝ => x+z) by fun_prop)).aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (hs.var_bounds _).1]
  exact (hs.var_bounds _).2.2
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentPriorMean 86313460aec56d22386ed3c6943b84ea25106b7cbc99555eecb92c060a58cb72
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

open Local.Low

def centeredCost (x m c u : ℝ) := (u-c)^2*exp ((u-m)*(x-m))
def centeredPair (x m c : ℝ) (p : ℝ × ℝ) := centeredCost x m c p.1 * likelihood (p.1-m) p.2

theorem Strip.pair_int (hs : Strip μ w b) (x m c : ℝ) :
    Integrable (centeredPair x m c) (μ.prod noise) := by
  have hm : Continuous (centeredPair x m c) := by unfold centeredPair centeredCost likelihood; fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨.of_forall (fun u => (tilt_total (u-m)).1.const_mul (centeredCost x m c u)),?_⟩
  have he (u z : ℝ) : ‖centeredPair x m c (u,z)‖ = centeredCost x m c u*likelihood (u-m) z :=
    Real.norm_of_nonneg (by unfold centeredPair centeredCost likelihood; positivity)
  simp_rw [he,integral_const_mul,fun u => (tilt_total (u-m)).2,mul_one]
  exact hs.int (by unfold centeredCost; fun_prop)

theorem Strip.fubini (hs : Strip μ w b) (x m c : ℝ) :
    Integrable (fun z => loss μ (x+z) c / Wits.Gaussian.W (x+z) m) noise ∧
    (∫ z, loss μ (x+z) c / Wits.Gaussian.W (x+z) m ∂noise) = ∫ u, centeredCost x m c u ∂μ := by
  have hi := hs.pair_int x m c
  have he (z : ℝ) : loss μ (x+z) c / Wits.Gaussian.W (x+z) m =
      ∫ u, centeredPair x m c (u,z) ∂μ := by
    rw [loss,← integral_div]
    apply integral_congr_ae
    filter_upwards with u
    rw [mul_div_assoc,tilted_ratio,centeredPair,centeredCost,mul_assoc]
  simp_rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f:=fun u z => centeredPair x m c (u,z)) hi]
  simp only [centeredPair,integral_const_mul,fun u => (tilt_total (u-m)).2,mul_one]

theorem Strip.prior (hs : Strip μ w b) (hm : m = ∫ u, u ∂μ)
    (hv : (∫ u, (u-m)^2 ∂μ) ≤ V) (c x : ℝ) :
    (∫ z, deriv (post μ) (x+z) ∂noise) ≤
    exp (V/2)*(∫ u, (u-c)^2*exp ((u-m)*(x-m)) ∂μ) := by
  obtain ⟨hi,he⟩ := hs.fubini x m c
  change _ ≤ exp (V/2)*∫ u, centeredCost x m c u ∂μ
  rw [← he,← integral_const_mul]
  apply integral_mono (hs.deriv_int x) (hi.const_mul _)
  intro z
  have hl : loss μ (x+z) (post μ (x+z)) ≤ loss μ (x+z) c := by
    rw [projection μ (x+z) c]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Zpos _ _).le)
  have hu := hs.density hm hv (x+z)
  rw [show -V/2=-(V/2) by ring,Real.exp_neg] at hu
  dsimp only
  rw [(posterior_variance μ _).deriv]
  apply le_trans (div_le_div₀ (Wits.Gaussian.loss_nonneg _ _ _) hl
    (mul_pos (inv_pos.mpr (Real.exp_pos _)) (Wpos _ _)) hu)
  have hw := Wpos (x+z) m
  exact le_of_eq (by field_simp)
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentY c04ac479dc3712ffe0d53d50835d1f69702da3921e9424889ea6941346e7e83d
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

variable {m₁ m₂ : ℝ}

def displacement (s θ W ξ : ℝ) := s*min ξ 0 + min W (θ*max ξ 0)

theorem displacement_mono (hs : 0 ≤ s) (hθ : 0 ≤ θ) (W : ℝ) :
    Monotone (displacement s θ W) :=
  fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left (min_le_min h le_rfl) hs)
    (min_le_min le_rfl (mul_le_mul_of_nonneg_left (max_le_max h le_rfl) hθ))

theorem displacement_cont (s θ W : ℝ) : Continuous (displacement s θ W) := by
  unfold displacement
  fun_prop

theorem displacement_neg (hW : 0 ≤ W) (hx : x ≤ 0) :
    displacement s θ W x = s*x := by
  simp [displacement,min_eq_left hx,max_eq_right hx,min_eq_right hW]

theorem displacement_pos (hx : 0 ≤ x) :
    displacement s θ W x = min W (θ*x) := by
  simp [displacement,min_eq_right hx,max_eq_left hx]

structure Slopes (f : ℝ → ℝ) (s θ w W L q : ℝ) : Prop where
  s_pos : 0 < s
  right : 0 ≤ θ
  hW : 0 ≤ W
  hL : 0 ≤ L
  hq : 0 ≤ q
  zero : f 0 = 0
  mono : MonotoneOn f (Icc (-L) q)
  left : ∀ x ∈ Icc (-L) 0, ∀ y ∈ Icc (-L) 0, |f x-f y| ≤ s*|x-y|
  span : ∀ x ∈ Icc (-L) q, f x ∈ Icc (-w) W
  slope : ∀ x ∈ Icc 0 q, f x ≤ θ*x

theorem Slopes.parts (h : Slopes f s θ w W L q) (hx : x ∈ Icc (-L) q) :
    -max (-displacement s θ W x) 0 ≤ f x ∧ f x ≤ max (displacement s θ W x) 0 := by
  have h0 : (0:ℝ) ∈ Icc (-L) q := ⟨neg_nonpos.mpr h.hL,h.hq⟩
  rcases le_total x 0 with he|he
  · rw [displacement_neg h.hW he]
    have h1 := h.left x ⟨hx.1,he⟩ 0 ⟨h0.1,le_rfl⟩
    rw [h.zero,sub_zero,sub_zero,abs_of_nonpos he] at h1
    have h2 := h.mono hx h0 he
    rw [h.zero] at h2
    exact ⟨by linarith [(abs_le.mp h1).1,le_max_left (-(s*x)) 0],h2.trans (le_max_right _ _)⟩
  rw [displacement_pos he]
  have h2 := h.mono h0 hx he
  rw [h.zero] at h2
  exact ⟨(neg_nonpos.mpr (le_max_right _ _)).trans h2,
    (le_min (h.span x hx).2 (h.slope x ⟨he,hx.2⟩)).trans (le_max_left _ _)⟩

theorem Slopes.center (h : Slopes f s θ w W L q) (hd : d ∈ Icc 0 (s*L))
    (hx : x ∈ Icc (-L) q) :
    |f x-f (-d/s)| ≤ |displacement s θ W x+d| := by
  have hs := h.s_pos
  have hd' : -d/s ∈ Icc (-L) 0 :=
    ⟨(le_div_iff₀ hs).mpr (by linarith [hd.2]),div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hd.1) hs.le⟩
  rcases le_total x 0 with he|he
  · rw [displacement_neg h.hW he]
    refine (h.left x ⟨hx.1,he⟩ _ hd').trans ?_
    rw [← abs_of_pos hs,← abs_mul,abs_of_pos hs]
    exact le_of_eq (congrArg abs (by field_simp; ring))
  have h1 := h.left 0 ⟨neg_nonpos.mpr h.hL,le_rfl⟩ _ hd'
  rw [h.zero,zero_sub,zero_sub,abs_neg,abs_neg,abs_of_nonpos hd'.2] at h1
  have h2 : s*(-(-d/s)) = d := by field_simp
  rw [h2] at h1
  have h3 := h.mono (show -d/s ∈ Icc (-L) q from ⟨hd'.1,hd'.2.trans h.hq⟩) hx (hd'.2.trans he)
  rw [abs_of_nonneg (sub_nonneg.mpr h3),displacement_pos he]
  exact le_trans (sub_le_iff_le_add'.mpr (by
    linarith [(abs_le.mp h1).1,le_min (h.span x hx).2 (h.slope x ⟨he,hx.2⟩)])) (le_abs_self _)

def cap0 (w b ℓ m₁ m₂ : ℝ) := max (m₁*(b+m₁)) ((w+m₂)*(ℓ+m₂))
def capY (w b ℓ m₁ m₂ Y : ℝ) := max (cap0 w b ℓ m₁ m₂) ((m₁+Y)*(b+m₁))

theorem cap_mono (hb : 0 ≤ b+m₁) (w ℓ m₂ : ℝ) : Monotone (capY w b ℓ m₁ m₂) :=
  fun _ _ he => max_le_max le_rfl (mul_le_mul_of_nonneg_right (add_le_add le_rfl he) hb)

theorem cap_neg (hb : 0 ≤ b+m₁) (hy : y ≤ 0) (w ℓ m₂ : ℝ) :
    capY w b ℓ m₁ m₂ y = cap0 w b ℓ m₁ m₂ :=
  max_eq_left ((mul_le_mul_of_nonneg_right (add_le_of_nonpos_right hy) hb).trans (le_max_left _ _))

theorem cap_bound (hm : m ∈ Icc (-m₁) m₂) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hw : 0 ≤ w) (hb : 0 ≤ b+m₁) (hv : v ∈ Icc (-w) (max y 0)) (hx : x ∈ Icc (-ℓ) b) :
    (v-m)*(x-m) ≤ capY w b ℓ m₁ m₂ y := by
  have h0 : 0 ≤ cap0 w b ℓ m₁ m₂ := le_max_of_le_left (mul_nonneg h₁ hb)
  have h0' : 0 ≤ capY w b ℓ m₁ m₂ y := le_max_of_le_left h0
  rcases le_total v m with h|h <;> rcases le_total x m with k|k
  · rw [← neg_mul_neg,neg_sub,neg_sub]
    exact le_max_of_le_left (le_max_of_le_right
      (mul_le_mul (by linarith [hm.2,hv.1]) (by linarith [hm.2,hx.1]) (sub_nonneg.mpr k)
        (add_nonneg hw h₂)))
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr k)).trans h0'
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr k)).trans h0'
  have h3 : x-m ≤ b+m₁ := by linarith [hx.2,hm.1]
  rcases le_max_iff.mp hv.2 with he|he
  · exact le_max_of_le_right (mul_le_mul (by linarith [hm.1]) h3 (sub_nonneg.mpr k)
      (by linarith [hm.1]))
  exact le_max_of_le_left (le_max_of_le_left (mul_le_mul (by linarith [hm.1]) h3
    (sub_nonneg.mpr k) h₁))
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentIteration 94753852c27ff733c32b08f9e48756f3983b368ec2d07363fbece498206cd25e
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

structure RowCurve (f g : ℝ → ℝ) (L q : ℝ) : Prop where
  cont : ContinuousOn f (Icc (-L) q)
  diff : Differentiable ℝ g
  grad : ∀ x ∈ Icc (-L) q, g (f x) = 0.08*(x-f x)

theorem RowCurve.gradient (h : RowCurve f g L q) (hx : x ∈ Ioo (-L) q)
    (hp : 0 < 0.04+deriv g (f x)/2) :
    HasDerivAt f (0.04/(0.04+deriv g (f x)/2)) x := by
  let F (u : ℝ) := u+12.5*g u
  have hd : HasDerivAt F (1+12.5*deriv g (f x)) (f x) :=
    (hasDerivAt_id' _).add ((h.diff _).hasDerivAt.const_mul _)
  have hn : 0 < 1+12.5*deriv g (f x) := by linarith
  have he : ∀ᶠ y in 𝓝 x, F (f y)=y := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    unfold F
    rw [h.grad y hy]
    ring
  convert hd.of_local_left_inverse (h.cont.continuousAt (Icc_mem_nhds hx.1 hx.2)) hn.ne' he using 1
  rw [div_eq_iff hp.ne', ← div_eq_inv_mul, eq_div_iff hn.ne']
  ring

theorem curve_step (h : RowCurve f g L q) (hs : Slopes f s θ w W L q)
    (hg : ∀ z ∈ Icc (-w) W, m ≤ deriv g z/2) (hm : 0 ≤ m)
    (ht : 0.04 < t*(0.04+m)) :
    ∀ x ∈ Ioo (-L) q, HasDerivAt f (deriv f x) x ∧ deriv f x < t := by
  intro x hx
  have hl := hg _ (hs.span x (Ioo_subset_Icc_self hx))
  have hp : 0 < 0.04+deriv g (f x)/2 := by linarith only [hl,hm]
  have h₁ := h.gradient hx hp
  have hn : 0 < t := pos_of_mul_pos_left (lt_trans (by norm_num) ht) (by linarith)
  refine ⟨h₁.differentiableAt.hasDerivAt,?_⟩
  rw [h₁.deriv,div_lt_iff₀ hp]
  exact ht.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hl]) hn.le)

theorem secant_le (hc : ContinuousOn f (Icc ℓ r))
    (hh : ∀ z ∈ Ioo ℓ r, HasDerivAt f (deriv f z) z ∧ deriv f z < t)
    (hx : ℓ ≤ x) (hy : y ≤ r) (h : x ≤ y) : f y-f x ≤ t*(y-x) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) h
    (hc.mono (Icc_subset_Icc hx hy)) (fun z hz => (hh z (Ioo_subset_Ioo hx hy hz)).1)
  rw [←(eq_div_iff (sub_pos.mpr h).ne').mp he]
  exact mul_le_mul_of_nonneg_right (hh z (Ioo_subset_Ioo hx hy hz)).2.le (sub_nonneg.mpr h.le)

theorem secant_abs (hc : ContinuousOn f (Icc ℓ r))
    (hm : MonotoneOn f (Icc ℓ r))
    (hh : ∀ z ∈ Ioo ℓ r, HasDerivAt f (deriv f z) z ∧ deriv f z < t)
    (hx : x ∈ Icc ℓ r) (hy : y ∈ Icc ℓ r) :
    |f x-f y| ≤ t*|x-y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hm hy hx h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact secant_le hc hh hy.1 hx.2 h
  rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr (hm hx hy h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact secant_le hc hh hx.1 hy.2 h

theorem Slopes.update (h : Slopes f (min s b) θ w W L q)
    (hc : ContinuousOn f (Icc (-L) q))
    (hh : ∀ z ∈ Ioo (-L) q, HasDerivAt f (deriv f z) z ∧ deriv f z < t)
    (ht : 0 < t) (hd : w ≤ u ∨ t*L ≤ u) (he : W ≤ v ∨ t*q ≤ v) :
    Slopes f (min t b) t u v L q := by
  have hb := (lt_min_iff.mp h.s_pos).2
  have hL := neg_nonpos.mpr h.hL
  have h' := h.hq
  have hz : 0 ≤ v := he.elim (h.hW.trans ·) ((mul_nonneg ht.le h').trans ·)
  refine ⟨lt_min ht hb,ht.le,hz,h.hL,h',h.zero,h.mono,?_,?_,?_⟩
  · intro x hx y hy
    rcases le_total t b with he|he
    · rw [min_eq_left he]
      exact secant_abs hc h.mono hh ⟨hx.1,hx.2.trans h'⟩ ⟨hy.1,hy.2.trans h'⟩
    rw [min_eq_right he]
    exact (h.left _ hx _ hy).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  · intro x hx
    have h₁ := secant_le hc hh (le_refl (-L)) h' hL
    have h₂ := secant_le hc hh hL (le_refl q) h'
    have h₃ := h.mono (left_mem_Icc.mpr (hL.trans h')) hx hx.1
    have h₄ := h.mono hx (right_mem_Icc.mpr (hL.trans h')) hx.2
    constructor
    · rcases hd with hd|hd
      · exact (neg_le_neg hd).trans (h.span _ hx).1
      linarith only [h₁,h.zero,h₃,hd]
    rcases he with he|he
    · exact (h.span _ hx).2.trans he
    linarith only [h₂,h.zero,h₄,he]
  intro x hx
  have hy := secant_le hc hh hL hx.2 hx.1
  simpa only [sub_zero,h.zero] using hy

theorem Slopes.cut (h : Slopes f s θ w 0.90 L q) (hc : RowCurve f g L q) (hq : q ≤ 5.75)
    (ha : 0.45 ≤ f q → 0.4934 < (g 0.45-g 0)/(2*0.45)) : Slopes f s θ w 0.45 L q := by
  refine { h with hW := by norm_num, span := fun x hx => ⟨(h.span x hx).1,?_⟩ }
  have hn : (0:ℝ) ∈ Icc (-L) q := ⟨neg_nonpos.mpr h.hL,h.hq⟩
  by_contra! hu
  have hp : 0 ≤ x := le_of_not_gt (fun hz => by linarith only [h.mono hx hn hz.le,h.zero,hu])
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hp
    (hc.cont.mono (Icc_subset_Icc hn.1 hx.2))
    (show (0.45:ℝ) ∈ Icc (f 0) (f x) from ⟨by rw [h.zero];norm_num,hu.le⟩)
  have hg := hc.grad 0 hn
  have hh := hc.grad y ((Icc_subset_Icc hn.1 hx.2) hy)
  rw [h.zero] at hg
  rw [he] at hh
  have hf := ha (hu.le.trans (h.mono hx (right_mem_Icc.mpr (hn.1.trans hn.2)) hx.2))
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2*0.45)] at hf
  linarith only [hf,hg,hh,hy.2,hx.2,hq]

def CurveCase (f g : ℝ → ℝ) (b L q w W s θ m : ℝ) :=
  Slopes f (min s b) θ w W L q → ∀ z ∈ Icc (-w) W, m ≤ deriv g z/2

structure LowerTests (f g : ℝ → ℝ) (b L q : ℝ) : Prop where
  start : 0.45 ≤ f q → 0.4934 < (g 0.45-g 0)/(2*0.45)
  one : CurveCase f g b L q 0.46 0.45 0.093 0.20 0.4830
  two : CurveCase f g b L q 0.46 0.45 0.080 0.080 0.6157
  three : CurveCase f g b L q 0.38 0.36 0.062 0.062 0.8090
  four : CurveCase f g b L q 0.305 0.29 0.050 0.050 0.8916
  five : CurveCase f g b L q 0.275 0.26 0.045 0.045 0.9139
  six : CurveCase f g b L q 0.265 0.25 0.043 0.043 0.92068

theorem iteration (hc : RowCurve f g L q) (hL : L ≤ 6.1) (hq : q ≤ 5.75)
    (h : Slopes f (min 0.093 b) 0.20 0.46 0.90 L q) (ht : LowerTests f g b L q) :
    Slopes f (min 0.04164 b) 0.04164 0.265 0.25 L q ∧
    ∀ x ∈ Icc (-L) q, 0.92068 ≤ deriv g (f x)/2 := by
  have h₀ := h.cut hc hq ht.start
  have h₁ := h₀.update hc.cont (curve_step (t:=0.080) hc h₀ (ht.one h₀)
    (by norm_num) (by norm_num)) (by norm_num) (Or.inl le_rfl) (Or.inl le_rfl)
  have h₂ := h₁.update hc.cont (curve_step (t:=0.062) hc h₁ (ht.two h₁)
    (by norm_num) (by norm_num)) (by norm_num)
    (Or.inr (by linarith only [hL] : 0.062*L ≤ 0.38)) (Or.inr (by linarith only [hq] : 0.062*q ≤ 0.36))
  have h₃ := h₂.update hc.cont (curve_step (t:=0.050) hc h₂ (ht.three h₂)
    (by norm_num) (by norm_num)) (by norm_num)
    (Or.inr (by linarith only [hL] : 0.050*L ≤ 0.305)) (Or.inr (by linarith only [hq] : 0.050*q ≤ 0.29))
  have h₄ := h₃.update hc.cont (curve_step (t:=0.045) hc h₃ (ht.four h₃)
    (by norm_num) (by norm_num)) (by norm_num)
    (Or.inr (by linarith only [hL] : 0.045*L ≤ 0.275)) (Or.inr (by linarith only [hq] : 0.045*q ≤ 0.26))
  have h₅ := h₄.update hc.cont (curve_step (t:=0.043) hc h₄ (ht.five h₄)
    (by norm_num) (by norm_num)) (by norm_num)
    (Or.inr (by linarith only [hL] : 0.043*L ≤ 0.265)) (Or.inr (by linarith only [hq] : 0.043*q ≤ 0.25))
  exact ⟨h₅.update hc.cont (curve_step (t:=0.04164) hc h₅ (ht.six h₅)
    (by norm_num) (by norm_num)) (by norm_num) (Or.inl le_rfl) (Or.inl le_rfl),
    fun x hx => ht.six h₅ _ (h₅.span x hx)⟩
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentActive 41cd9fab50cd2603b4deef00d4fe2542297138e5ab5f47c12afc12f4f0ef12db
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

open Local.Low Trace Packet Saving.Near
open Outer Outer.Debit Outer.Debit.Late

def arc (T : ℝ → ℝ) (a q x : ℝ) := if x=a+q then leftSignal T (a+q) else T x

theorem arc_left (hq : 0 < q) (hx : x ≤ a) : arc T a q x=T x :=
  if_neg (by linarith)

theorem arc_right (T : ℝ → ℝ) (a q x : ℝ) :
    arc T a q (a+x) = sideValue T a q x := by
  simp only [arc,sideValue,add_right_inj]

theorem incoming_branch (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hx : x ∈ Icc ℓ a) :
    inverseBranch (R (p.fit T)) a x = T x ∧
    AnalyticAt ℝ (inverseBranch (R (p.fit T)) a) x ∧
    deriv (inverseBranch (R (p.fit T)) a) x ∈ Ioo (0:ℝ) (boundSlope a) := by
  obtain ⟨_,hp⟩ := hi.profile
  refine ⟨?_,hp.2.2.2.2.2.2.2.1 _ hx⟩
  rcases hx.1.eq_or_lt with he|he
  · subst x
    exact hp.2.2.2.2.1
  have ho : Opt 0.04 (R (p.fit T)) x (T x) := by
    rw [← hk]
    exact (Remote.canonical_policy ht).opt x
  have hu := (hp.2.2.2.2.2.2.1 x ⟨he,hx.2⟩).2 _ ho
  exact (physical_branch ht hu ho).1

theorem reach_continuous (ho : Reach T f a q) :
    ContinuousOn (arc T a q) (Icc a (a+q)) := by
  intro x hx
  have hc (y : ℝ) (hy : y ∈ Icc a (a+q)) : y-a ∈ Icc 0 q :=
    ⟨sub_nonneg.mpr hy.1,by linarith only [hy.2]⟩
  have hu (y : ℝ) (hy : y ∈ Icc a (a+q)) :
      Opt 0.04 f y (arc T a q y) ∧ arc T a q y-a < 0.90 := by
    have hs := ho.slab _ (hc y hy)
    rw [←arc_right,show a+(y-a)=y by ring] at hs
    exact ⟨hs.1,hs.2.2.1⟩
  have hr := ho.regular _ (hc x hx)
  rw [←arc_right,show a+(x-a)=x by ring] at hr
  obtain ⟨F,hF,he,_,_,hh⟩ := hr
  rw [show a+(x-a)=x by ring] at hF he hh
  have hp : arc T a q =ᶠ[𝓝[Icc a (a+q)] x] F := by
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
    exact (hy (hc _ hy') _ (hu y hy').1 (hu y hy').2).symm
  exact hF.continuousAt.continuousWithinAt.congr_of_eventuallyEq hp he.symm

theorem entered_arc (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (ho : Reach T (R (p.fit T)) a q) :
    let f := arc T a q
    ContinuousOn f (Icc ℓ (a+q)) ∧ f a = a ∧
    ∀ x ∈ Icc ℓ (a+q), Opt 0.04 (R (p.fit T)) x (f x) := by
  have hq : 0 < q := by linarith only [ho.lower]
  have hl : ℓ ≤ a := by linarith only [(limits a).1,hi.length.1]
  have h₁ : ContinuousOn (arc T a q) (Icc ℓ a) := by
    have hc : ContinuousOn (inverseBranch (R (p.fit T)) a) (Icc ℓ a) :=
      fun _ hx => (incoming_branch ht hk hi hx).2.1.continuousAt.continuousWithinAt
    exact hc.congr (fun x hx => (arc_left hq hx.2).trans (incoming_branch ht hk hi hx).1.symm)
  refine ⟨?_,?_,fun x _ => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hl (show a ≤ a+q by linarith)]
    exact h₁.union_of_isClosed (reach_continuous ho) isClosed_Icc isClosed_Icc
  · obtain ⟨_,hp⟩ := hi.profile
    rw [arc_left hq le_rfl,← (incoming_branch ht hk hi (right_mem_Icc.mpr hl)).1]
    exact hp.2.2.2.2.2.1
  by_cases he : x=a+q
  · subst x
    rw [arc_right]
    exact (ho.slab q (right_mem_Icc.mpr hq.le)).1
  rw [arc,if_neg he,← hk]
  exact (Remote.canonical_policy ht).opt x

theorem later_start (hi : IncomingData T f ℓ a) (ho : Reach T f a q)
    (hq : q ∈ Ioo (2.30:ℝ) 5.75) (hg : 4.2 < T (a+q)-leftSignal T (a+q)) :
    a-ℓ ∈ Icc (1.9:ℝ) 6.1 ∧ (a < 20 → a-ℓ ≤ 4.78) ∧
    q ∈ Ioo (2.30:ℝ) 5.75 ∧ a-T ℓ ∈ Ioo (0:ℝ) 0.46 ∧
    f a < 0.22 ∧ f (T ℓ) < 0.24 ∧
    (∀ x ∈ Icc ℓ a, deriv (inverseBranch f a) x < 0.093 ∧
      (20 ≤ a → deriv (inverseBranch f a) x < 0.074)) ∧
    (∀ x ∈ Icc 0 q, arc T a q (a+x)-a ≤ 0.20*x ∧ arc T a q (a+x)-a < 0.90) ∧
    4.2 < T (a+q)-arc T a q (a+q) := by
  obtain ⟨_,hp⟩ := hi.profile
  refine ⟨⟨(limits a).1.trans hi.length.1,hi.length.2.trans (limits a).2.1⟩,
    fun ha => ?_,hq,hi.offset,hi.risk,hi.traceRisk,fun x hx => ?_,fun x hx => ?_,?_⟩
  · simpa only [maxLength,if_pos ha.le] using hi.length.2
  · have hs := (hp.2.2.2.2.2.2.2.1 x hx).2.2
    refine ⟨hs.trans_le (limits a).2.2.1,fun ha => ?_⟩
    simpa only [boundSlope,if_neg (not_lt.mpr ha)] using hs
  · rw [arc_right]
    exact ⟨(ho.slab x hx).2.2.2.1,(ho.slab x hx).2.2.1⟩
  simpa only [arc,if_pos rfl] using! hg

theorem beyond_first (hi : IncomingData T f ℓ a) (ha : a+4.2 < b) : 13 < b := by
  linarith only [hi.first,ha]

open Wits.Dual

theorem inverse_interior (ht : T ∈ p.canonical) (hc : ContinuousOn f (Icc ℓ r))
    (ho : ∀ y ∈ Icc ℓ r, Opt 0.04 (R (p.fit T)) y (f y))
    (hb : CurvatureRange (p.fit T) f ℓ r) (hx : x ∈ Ioo ℓ r) :
    HasDerivAt f (0.04/(0.04+deriv (deriv (R (p.fit T))) (f x)/2)) x := by
  let g := R (p.fit T)
  let d := deriv (deriv g) (f x)
  have hm : 0.92068 ≤ d/2 := (hb _ (Ioo_subset_Icc_self hx)).1
  have hp : 0 < 1+(2*0.04)⁻¹*d := by linarith
  have hd : HasDerivAt (inverseState 0.04 g) (1+(2*0.04)⁻¹*d) (f x) :=
    (hasDerivAt_id' (f x)).add (((actual ht).diff₂ (f x)).hasDerivAt.const_mul _)
  have he : ∀ᶠ y in 𝓝 x, inverseState 0.04 g (f y)=y := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    have hh := Wits.stationary (ho _ hy) ((actual ht).diff (f y)).hasDerivAt
    unfold inverseState g
    linarith only [hh]
  have hc' := hc.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have ht' := hd.of_local_left_inverse hc' hp.ne' he
  change HasDerivAt f (0.04/(0.04+d/2)) x
  convert ht' using 1
  have hn : 0 < 0.04+d/2 := by linarith
  rw [div_eq_iff hn.ne', ← div_eq_inv_mul, eq_div_iff hp.ne']
  ring

theorem actual_arc (ht : T ∈ p.canonical) (hc : ContinuousOn f (Icc ℓ r))
    (ho : ∀ y ∈ Icc ℓ r, Opt 0.04 (R (p.fit T)) y (f y))
    (hb : CurvatureRange (p.fit T) f ℓ r) :
    Branch f ℓ r ∧ ∀ x ∈ Ioo ℓ r, deriv f x ∈ Ioo (0.021:ℝ) 0.04164 := by
  have hs (x : ℝ) (hx : x ∈ Ioo ℓ r) : deriv f x ∈ Ioo (0.021:ℝ) 0.04164 := by
    have he := (inverse_interior ht hc ho hb hx).deriv
    have hk := hb x (Ioo_subset_Icc_self hx)
    apply slope_from_bounds _ hk
    rw [mul_comm]
    exact (eq_div_iff (by linarith only [hk.1] : 0.04+deriv (deriv (R (p.fit T))) (f x)/2 ≠ 0)).mp he
  refine ⟨⟨hc,fun x hx => ⟨(inverse_interior ht hc ho hb hx).differentiableAt,?_,?_⟩⟩,hs⟩
  · exact le_trans (by norm_num) (hs _ hx).1.le
  exact le_trans (hs _ hx).2.le (by norm_num)

theorem later_complete (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (ho : Reach T (R (p.fit T)) a q)
    (hl : 6.45 ≤ ℓ) (hb : CurvatureRange (p.fit T) (arc T a q) ℓ (a+q)) :
    let G := inverseBranch (R (p.fit T)) a
    EqOn G (arc T a q) (Icc ℓ (a+q)) ∧ BranchResult p (p.fit T) G ℓ (a+q) := by
  let F := arc T a q
  let G := inverseBranch (R (p.fit T)) a
  have ha : a ∈ Ioo ℓ (a+q) :=
    ⟨by linarith only [(limits a).1,hi.length.1],by linarith only [ho.lower]⟩
  have hA := Ioo_subset_Icc_self ha
  obtain ⟨hc,he,hf⟩ := entered_arc ht hk hi ho
  obtain ⟨hn,_⟩ := actual_arc ht hc hf hb
  have hL := hi.length.2.trans (limits a).2.1
  have hq : a+q-a ≤ 5.75 := by linarith only [ho.upper]
  have hh : F '' Icc ℓ (a+q) ⊆ low (R (p.fit T)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (branch_risk ht hn hf hA he hi.risk hL hq hx).trans (by norm_num)
  have ho' (x : ℝ) (hx : x ∈ Icc ℓ (a+q)) : F x ∈ basin (R (p.fit T)) a :=
    (isPreconnected_Icc.image F hc).subset_connectedComponentIn ⟨a,hA,he⟩ hh (mem_image_of_mem F hx)
  have hd : EqOn G F (Icc ℓ (a+q)) := fun _ hx =>
    (physical_branch ht (ho' _ hx) (hf _ hx)).1
  refine ⟨hd,complete_branch ht hp ?_ ?_ ha ((hd hA).trans he) hi.risk hL hq (Or.inr hl)⟩
  · intro x hx
    change Opt 0.04 (R (p.fit T)) x (G x) ∧ G x ∈ basin (R (p.fit T)) a
    rw [hd hx]
    exact ⟨hf _ hx,ho' _ hx⟩
  intro x hx
  change deriv (deriv (R (p.fit T))) (G x)/2 ∈ Icc _ _
  rw [hd hx]
  exact hb _ hx

theorem later_jump (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (ho : Reach T (R (p.fit T)) a q)
    (hl : 6.45 ≤ ℓ) (hb : CurvatureRange (p.fit T) (arc T a q) ℓ (a+q))
    (hq : 2.30 ≤ q) (hj : 4.2 < T (a+q)-leftSignal T (a+q))
    (hR : R (p.fit T) (T (a+q)) ≤ 0.22) :
    4.6 < T (a+q)-leftSignal T (a+q) := by
  have h₀ : ℓ < a+q := by linarith only [(limits a).1,hi.length.1,hq]
  have hl' := left_mem_Icc.mpr h₀.le
  have hr' := right_mem_Icc.mpr h₀.le
  obtain ⟨he,h⟩ := later_complete ht hk hp hi ho hl hb
  obtain ⟨_,_,hf⟩ := entered_arc ht hk hi ho
  have hf' := hf _ hr'
  have hw := h.width
  rw [he hr',he hl'] at hw
  rw [arc,if_pos rfl] at hf' hw
  exact big_jump ht hk (hf _ hl') hf' hj.le hw
    (actual_fraction hp (show 10 ≤ a by linarith only [hi.first])
      ((limits a).1.trans hi.length.1) (by linarith only [hq])) hR

theorem actual_prefix (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hy : -1.9 ≤ y) :
    incoming (p.source.map T) (T ℓ) (-y) ≤ 2.3*exp (-4.2*(y+1.9)) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hm := mono_choice (by norm_num : (0:ℝ) < 0.04) ho
  have hl : Opt 0.04 (R (p.fit T)) ℓ (leftSignal T ℓ) :=
    closed_choice (actual ht).diff.continuous (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hm.tendsto_nhdsLT ℓ) (.of_forall ho)
  obtain ⟨hs,he,_⟩ := exit_conditions ht hk hl hl hi.jump.le (by linarith)
  exact prefix_estimate (signal_moment p.source_moment.1 ht.1).2.1
    (hs.mono fun _ hx => hi.jump.le.trans hx) (he.symm ▸ Geo.tpos p ℓ) hi.traceRisk.le hy

def centeredArc (T : ℝ → ℝ) (a q x : ℝ) := arc T a q (a+x)-a
def centeredGrad (h : ℝ → ℝ) (a x : ℝ) := deriv (R h) (a+x)

theorem active_entry (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (ho : Reach T (R (p.fit T)) a q) :
    let F := arc T a q
    let G := inverseBranch (R (p.fit T)) a
    EqOn F G (Icc ℓ a) ∧ MonotoneOn F (Icc ℓ (a+q)) ∧
      ∀ x ∈ Icc ℓ a, ∀ y ∈ Icc ℓ a, |F x-F y| ≤ boundSlope a * |x-y| := by
  let F := arc T a q
  let G := inverseBranch (R (p.fit T)) a
  have hq : 0 < q := by linarith only [ho.lower]
  have he : EqOn F G (Icc ℓ a) :=
    fun _ hx => (arc_left hq hx.2).trans (incoming_branch ht hk hi hx).1.symm
  obtain ⟨hc,_,hf⟩ := entered_arc ht hk hi ho
  have hm : MonotoneOn F (Icc ℓ (a+q)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hh
    · exact le_rfl
    exact ordered (by norm_num) hh (hf x hx) (hf y hy)
  have hs : Icc ℓ a ⊆ Icc ℓ (a+q) := Icc_subset_Icc le_rfl (by linarith)
  have hd : ContinuousOn G (Icc ℓ a) := (hc.mono hs).congr he.symm
  have hm' : MonotoneOn G (Icc ℓ a) := by
    intro x hx y hy hxy
    rw [←he hx,←he hy]
    exact hm (hs hx) (hs hy) hxy
  refine ⟨he,hm,fun x hx y hy => ?_⟩
  change |F x-F y| ≤ _
  rw [he hx,he hy]
  exact secant_abs hd hm' (fun z hz =>
    let h := (incoming_branch ht hk hi (Ioo_subset_Icc_self hz)).2
    ⟨h.1.differentiableAt.hasDerivAt,h.2.2⟩) hx hy

theorem input_bound (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (ho : Reach T (R (p.fit T)) a q) :
    Slopes (centeredArc T a q) (min 0.093 (boundSlope a)) 0.20 0.46 0.90 (a-ℓ) q := by
  obtain ⟨_,hm,hs⟩ := active_entry ht hk hi ho
  obtain ⟨_,he,_⟩ := entered_arc ht hk hi ho
  have hq : 0 < q := by linarith only [ho.lower]
  have hx (x : ℝ) (h : x ∈ Icc (-(a-ℓ)) q) : a+x ∈ Icc ℓ (a+q) :=
    ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hy (x : ℝ) (h : x ∈ Icc (-(a-ℓ)) 0) : a+x ∈ Icc ℓ a :=
    ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hl : 0 ≤ a-ℓ := by linarith only [hi.length.1,(limits a).1]
  rw [min_eq_right (limits a).2.2.1]
  refine ⟨(limits a).2.2.2,by norm_num,by norm_num,hl,hq.le,by simp [centeredArc,he],
    fun x hx' y hy' hxy => ?_,fun x hx' y hy' => ?_,fun x hx' => ?_,fun x hx' => ?_⟩
  · exact sub_le_sub_right (hm (hx _ hx') (hx _ hy') (by linarith)) _
  · simpa only [centeredArc,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub] using
      hs _ (hy _ hx') _ (hy _ hy')
  · have h₁ := hm (left_mem_Icc.mpr (by linarith : ℓ ≤ a+q)) (hx _ hx') (hx _ hx').1
    have h₂ := hm (hx _ hx') (right_mem_Icc.mpr (by linarith : ℓ ≤ a+q)) (hx _ hx').2
    rw [arc_left hq (show ℓ ≤ a by linarith)] at h₁
    rw [arc_right T a q q] at h₂
    unfold centeredArc
    exact ⟨by linarith only [h₁,hi.offset.2],by linarith only [h₂,(ho.slab q ⟨hq.le,le_rfl⟩).2.2.1]⟩
  rw [centeredArc,arc_right]
  exact (ho.slab x hx').2.2.2.1

theorem grad_deriv (ht : T ∈ p.canonical) (a x : ℝ) :
    HasDerivAt (centeredGrad (p.fit T) a) (deriv (deriv (R (p.fit T))) (a+x)) x := by
  simpa only [mul_one,centeredGrad,Function.comp_def] using!
    (((actual ht).diff₂ (a+x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_add a))

theorem centered_row (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (ho : Reach T (R (p.fit T)) a q) :
    RowCurve (centeredArc T a q) (centeredGrad (p.fit T) a) (a-ℓ) q := by
  obtain ⟨hc,_,hf⟩ := entered_arc ht hk hi ho
  have hh : MapsTo (fun x => a+x) (Icc (-(a-ℓ)) q) (Icc ℓ (a+q)) :=
    fun x hx => show a+x ∈ Icc ℓ (a+q) from ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  refine ⟨(hc.comp (by fun_prop) hh).sub continuousOn_const,
    fun x => (grad_deriv ht a x).differentiableAt,fun x hx => ?_⟩
  have hd := Wits.stationary (hf _ (hh hx)) ((actual ht).diff _).hasDerivAt
  unfold centeredGrad centeredArc
  rw [show a+(arc T a q (a+x)-a)=arc T a q (a+x) by ring]
  linarith only [hd]

theorem actual_curvature (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (ho : Reach T (R (p.fit T)) a q)
    (hl : LowerTests (centeredArc T a q) (centeredGrad (p.fit T) a) (boundSlope a) (a-ℓ) q)
    (hu : ∀ x ∈ Icc ℓ (a+q), deriv (deriv (R (p.fit T))) (arc T a q x)/2 ≤ 1.855) :
    CurvatureRange (p.fit T) (arc T a q) ℓ (a+q) := by
  have hb := (iteration (centered_row ht hk hi ho) (hi.length.2.trans (limits a).2.1)
    ho.upper (input_bound ht hk hi ho) hl).2
  intro x hx
  have hd := hb (x-a) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  rw [(grad_deriv ht _ _).deriv,centeredArc,show a+(x-a)=x by ring,
    show a+(arc T a q x-a)=arc T a q x by ring] at hd
  exact ⟨hd,hu x hx⟩
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentThrough 68ee92c598241ae42a96bf3f960bbb6b8269f2cfdcdc8064b7ccf1c2daa52ef9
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

open Local.Low Trace Packet PacketEstimate
open Saving.Near

def HalfAtMost (h f : ℝ → ℝ) (ℓ r M : ℝ) :=
  ∀ x ∈ Icc ℓ r, deriv (deriv (R h)) (f x)/2 ≤ M

structure FiniteRanges (p : Parameters) (T : ℝ → ℝ) : Prop where
  central : ∀ {x a y ℓ r}, |a| ≤ 4 → Junction (R (p.fit T)) x a ℓ →
    Junction (R (p.fit T)) a y r → Regular (R (p.fit T)) a ℓ r →
    HalfAtMost (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r 1.667
  first : ∀ {c a b ℓ r}, Junction (R (p.fit T)) c a ℓ →
    Geo.Exterior (R (p.fit T)) T a b r → Regular (R (p.fit T)) a ℓ r →
    Saving.Entered (R (p.fit T)) T a b r →
    HalfAtMost (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r 1.703
  later : ∀ {ℓ a q b}, 6.45 ≤ ℓ → a ≤ 41 → IncomingData T (R (p.fit T)) ℓ a →
    Step T (R (p.fit T)) a q b →
    LowerTests (centeredArc T a q) (centeredGrad (p.fit T) a) (boundSlope a) (a-ℓ) q ∧
      HalfAtMost (p.fit T) (arc T a q) ℓ (a+q) (if a < 20 then 1.855 else 1.793)

theorem center_value (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a) :
    inverseBranch (R (p.fit T)) a a = a := by
  have hb : a ∈ basin (R (p.fit T)) a := mem_connectedComponentIn ha.1
  have hc := (inverse_on_basin (actual ht) a).injOn.leftInvOn_invFunOn hb
  simpa only [inverseBranch,Wits.Dual.inverseState,ha.2,mul_zero,add_zero] using hc

theorem local_result (ht : T ∈ p.canonical) (hp : p.σ=5)
    (ha : Center (R (p.fit T)) a) (hm : R (p.fit T) a < 0.16)
    (hL : a-ℓ ∈ Ioo (2.5:ℝ) 4) (hq : r-a ∈ Ioo (2.45:ℝ) 4.15)
    (hl : ∀ x ∈ Icc ℓ a, BranchData (R (p.fit T)) a x)
    (hr : ∀ x ∈ Icc a r, BranchData (R (p.fit T)) a x)
    (h : Regular (R (p.fit T)) a ℓ r)
    (hu : HalfAtMost (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r M)
    (hM : M ≤ 1.855) :
    BranchResult p (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r := by
  have hd (x : ℝ) (hx : x ∈ Icc ℓ r) : BranchData (R (p.fit T)) a x := by
    rcases le_total x a with he|he
    · exact hl x ⟨hx.1,he⟩
    exact hr x ⟨he,hx.2⟩
  refine complete_branch ht hp (fun x hx => ⟨(hd x hx).1,(hd x hx).2.1⟩) ?_
    ⟨by linarith only [hL.1],by linarith only [hq.1]⟩ (center_value ht ha)
    (by linarith only [hm]) (by linarith only [hL.2]) (by linarith only [hq.2])
    (Or.inl (by linarith only [hL.2,hq.2]))
  intro x hx
  exact ⟨le_trans (by norm_num) (h x hx).2.2.1.le,(hu x hx).trans hM⟩

theorem central_complete (ht : T ∈ p.canonical) (hp : p.σ=5) (hc : FiniteRanges p T)
    (h : MainAndOuter (R (p.fit T)) T) (ha : Center (R (p.fit T)) a) (hw : |a| ≤ 4) :
    ∃ ℓ r, BranchResult p (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r := by
  obtain ⟨x,l,y,r,hl,hr,hf⟩ := h.1 a ha hw
  have hq : r-a ∈ Ioo (2.45:ℝ) 4.15 :=
    ⟨by linarith only [hr.left.1],by linarith only [hr.left.2]⟩
  exact ⟨l,r,local_result ht hp ha hr.close.1 hl.right hq hl.higher hr.lower hf
    (hc.central hw hl hr hf) (by norm_num)⟩

theorem first_complete (ht : T ∈ p.canonical) (hp : p.σ=5) (hc : FiniteRanges p T)
    (hl : Junction (R (p.fit T)) c a ℓ) (hr : Geo.Exterior (R (p.fit T)) T a b r)
    (hf : Regular (R (p.fit T)) a ℓ r) (he : Saving.Entered (R (p.fit T)) T a b r) :
    BranchResult p (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r ∧
    4.6 < T r-leftSignal T r ∧ 6.45 ≤ r := by
  exact ⟨local_result ht hp hl.pair.2.1 hl.close.2.1 hl.right he.1 hl.higher hr.outgoing hf
      (hc.first hl hr hf he) (by norm_num),by linarith only [he.2.2.1],
    by linarith only [hr.start.1,he.1.1]⟩

theorem state_at {n : ℕ} (h : Chain T f n a b) (hi : IncomingData T f ℓ a) (hl : 6.45 ≤ ℓ)
    (he : Center f x) (hx : a ≤ x) (hb : x < b) :
    ∃ r q y, 6.45 ≤ r ∧ IncomingData T f r x ∧ Step T f x q y := by
  induction h generalizing ℓ with
  | start => exact (not_lt_of_ge hx hb).elim
  | @add n a q b c hs _ ih =>
    rcases hx.eq_or_lt with hy|hy
    · subst x
      exact ⟨ℓ,q,b,hl,hi,hs⟩
    exact ih hs.incoming (by linarith only [hi.first,hs.advance.1]) (no_skip hs he hy) hb

theorem bounded_step (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5)
    (hc : FiniteRanges p T) (hl : 6.45 ≤ ℓ) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b) :
    let G := inverseBranch (R (p.fit T)) a
    EqOn G (arc T a q) (Icc ℓ (a+q)) ∧ BranchResult p (p.fit T) G ℓ (a+q) ∧
    4.6 < T (a+q)-leftSignal T (a+q) := by
  obtain ⟨h₁,h₂⟩ := hc.later hl ha hi hs
  have hh := actual_curvature ht hk hi hs.reached h₁ (fun x hx =>
    (h₂ x hx).trans (by split <;> norm_num))
  obtain ⟨he,hf⟩ := later_complete ht hk hp hi hs.reached hl hh
  exact ⟨he,hf,later_jump ht hk hp hi hs.reached hl hh hs.advance.1.le
    hs.incoming.jump hs.nextRisk.le⟩

theorem every_later (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5)
    (hc : FiniteRanges p T) (ha : Advances T (R (p.fit T)))
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hl : 6.45 ≤ ℓ)
    (he : Center (R (p.fit T)) x) (hx : x ∈ Icc a 41) :
    ∃ r q y, Step T (R (p.fit T)) x q y ∧
      EqOn (inverseBranch (R (p.fit T)) x) (arc T x q) (Icc r (x+q)) ∧
      BranchResult p (p.fit T) (inverseBranch (R (p.fit T)) x) r (x+q) ∧
      4.6 < T (x+q)-leftSignal T (x+q) := by
  obtain ⟨_,_,b,hh,hb⟩ := reaches_41 ha hi
  obtain ⟨r,q,y,hr,hi',hs⟩ := state_at hh hi hl he hx.1 (hx.2.trans_lt hb)
  exact ⟨r,q,y,hs,bounded_step ht hk hp hc hr hx.2 hi' hs⟩

def EachRay (p : Parameters) (T : ℝ → ℝ) (x : ℝ) :=
  ∃ ℓ r, BranchResult p (p.fit T) (inverseBranch (R (p.fit T)) x) ℓ r ∧
    (4 < x → 4.6 < T r-leftSignal T r)

def EntryAt (f T : ℝ → ℝ) :=
  ∀ c a b r y, Junction f c a r → Geo.Exterior f T a b y →
    Regular f a r y → PacketEstimate.Separated f c a r → Saving.Entered f T a b y

structure RayData (p : Parameters) (T : ℝ → ℝ) : Prop where
  packet : MainAndOuter (R (p.fit T)) T
  located : Geo.Locations (R (p.fit T))
  entry : EntryAt (R (p.fit T)) T
  advances : Advances T (R (p.fit T))
  tables : FiniteRanges p T

theorem one_ray (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5) (hd : RayData p T)
    (he : Center (R (p.fit T)) x) (hx : x ∈ Icc (-4) 41) : EachRay p T x := by
  rcases le_or_gt x 4 with hs|hs
  · obtain ⟨ℓ,r,hh⟩ := central_complete ht hp hd.tables hd.packet he (abs_le.mpr ⟨hx.1,hs⟩)
    exact ⟨ℓ,r,hh,fun h => (not_lt.mpr hs h).elim⟩
  obtain ⟨c,a,b,_,r,y,hw,hj,hr,_,hf,hsep⟩ := hd.packet.2.2
  have hentry := hd.entry c a b r y hj hr hf hsep
  have h₁ := first_complete ht hp hd.tables hj hr hf hentry
  have ha : a ≤ x := hj.pair.2.2.2 _ he ((abs_le.mp hw).2.trans_lt hs)
  rcases ha.eq_or_lt with h|h
  · subst x
    exact ⟨r,y,h₁.1,fun _ => h₁.2.1⟩
  have hb := hr.incoming.next.2.2.2 _ he h
  obtain ⟨h₂,h₃,h₄⟩ := hd.located.bounds a b hr.incoming.next
  have h₅ := Geo.position hr.start h₂ h₃ h₄ hr.spacing
  have hi := base_step hentry h₅.1 h₅.2
  obtain ⟨l,q,_,_,_,hw',hj'⟩ := every_later ht hk hp hd.tables hd.advances hi h₁.2.2 he ⟨hb,hx.2⟩
  exact ⟨l,x+q,hw',fun _ => hj'⟩

theorem both_rays (ht : T ∈ p.canonical) (hs : S ∈ p.canonical)
    (hk : p.k^2=0.04) (hp : p.σ=5) (hd : RayData p T) (hd' : RayData p S)
    (hr : R (p.fit S) = fun y => R (p.fit T) (-y))
    (he : Center (R (p.fit T)) x) (hx : x ∈ Icc (-41) 41) :
    if x < 0 then EachRay p S (-x) else EachRay p T x := by
  split
  · rename_i h
    apply one_ray hs hk hp hd' _ ⟨by linarith,by linarith only [hx.1]⟩
    rw [hr,center_reflected,neg_neg]
    exact he
  exact one_ray ht hk hp hd he ⟨by linarith,hx.2⟩
end Wits.Gaussian.V14.Adjacent

end
end

-- V14SlopeSplit cb5d98ace5b990e1e50338ba2a0b1a3f143e923a5ea34d84837d2e2aa24d2951
section

/-! The upper estimate for the conditional variance and the upper slope do
    not require an upper bound on the curvature. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided
open Parameters Transfer Central Local Local.Low Trace Packet PacketEstimate
open Outer Outer.Debit Outer.Debit.Late
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option Elab.async false
variable {p : Parameters} {T h f : ℝ → ℝ}
variable {x y t s r a b ℓ : ℝ}

/-- The one-sided half of the independent-copy comparison. -/
theorem variance_upper (p : Parameters) (hab : a < b) (hf : Branch f a b) :
    signalVar p f a b ≤ 0.042^2*Source.variance p a b := by
  let u := fun x => x-a-Source.mean p a b
  let v := fluctuation p f a b
  have hu : ContinuousOn u (Icc a b) := by unfold u; fun_prop
  have hv : ContinuousOn v (Icc a b) := hf.continuous.sub continuousOn_const
  have h1 : (∫ x in Ioc a b, u x ∂p.source) = 0 := source_center p hab
  have h2 : (∫ x in Ioc a b, v x ∂p.source) = 0 := fluctuation_zero p hab hf
  have pair (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (he : x ≤ y) :
      (f y-f x)^2 ≤ 0.042^2*(y-x)^2 := by
    obtain ⟨hl,hr⟩ := hf.difference hx.1 hy.2 he
    rw [←mul_pow]
    exact pow_le_pow_left₀ hl hr 2
  have hi := copy_compare (A:=1) (B:=0.042^2) hab hv hu h2 h1 (by
    intro x hx y hy
    rw [one_mul,show v x-v y=f x-f y by unfold v fluctuation; ring,
      show u x-u y=x-y by unfold u; ring]
    rcases le_total y x with h|h
    · exact pair _ _ hy hx h
    rw [sub_sq_comm x y,sub_sq_comm (f x) (f y)]
    exact pair _ _ hx hy h)
  rw [one_mul] at hi
  exact hi

theorem variance_pair (hp : p.σ=5) (hab : a < b) (hf : Branch f a b)
    (h : b-a ≤ 8.30 ∨ 6.45 ≤ a) :
    Source.variance p a b < 5.75 ∧ signalVar p f a b < 0.0102 := by
  have hv := total_variance hp hab h
  exact ⟨hv,by linarith only [variance_upper p hab hf,hv]⟩

/-- Equivalences with the exact thresholds, including strictness. -/
theorem sharp_thresholds (ht : 0 < t) (he : (0.04+s)*t=0.04) :
    (0.021 < t ↔ s < 979/525) ∧ (t < 0.04164 ↔ 23959/26025 < s) := by
  constructor
  · constructor
    · intro h
      apply lt_of_mul_lt_mul_right _ ht.le
      linarith only [he,h]
    intro h
    linarith only [he,mul_lt_mul_of_pos_right h ht]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_right _ ht.le
    linarith only [he,h]
  intro h
  linarith only [he,mul_lt_mul_of_pos_right h ht]

/-- The right side of this equivalence is the condition
    on the curvature for the lower bound in the paper. -/
theorem floor_iff (ht : T ∈ p.canonical) (ha : CompleteArc p T a ℓ r) :
    (∀ x ∈ Icc ℓ r, 0.021 < deriv (inverseBranch (R (p.fit T)) a) x) ↔
    (∀ x ∈ Icc ℓ r,
      deriv (deriv (R (p.fit T))) (inverseBranch (R (p.fit T)) a x)/2 < 979/525) := by
  have h (x : ℝ) (hx : x ∈ Icc ℓ r) := physical_branch ht (ha x hx).2 (ha x hx).1
  constructor <;> intro hh x hx
  · exact (sharp_thresholds (h x hx).2.2.1 (h x hx).2.2.2).1.mp (hh x hx)
  exact (sharp_thresholds (h x hx).2.2.1 (h x hx).2.2.2).1.mpr (hh x hx)

end Wits.Gaussian.V14.Adjacent.OneSided

end
end

-- V14SlopeArc 3cf638d35332e5d8363ef2af2352f25fb7b4d8df702d7082848cd8aecb6eacc0
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided
open Parameters Transfer Central Local Local.Low Trace Packet PacketEstimate
open Outer Outer.Debit Outer.Debit.Late
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option Elab.async false
variable {p : Parameters} {T h f : ℝ → ℝ}
variable {x y t s r a b ℓ : ℝ}

def LowBound (h f : ℝ → ℝ) (ℓ r : ℝ) :=
  ∀ x ∈ Icc ℓ r, 23959/26025 < deriv (deriv (R h)) (f x)/2

def HighBound (h f : ℝ → ℝ) (ℓ r : ℝ) :=
  ∀ x ∈ Icc ℓ r, deriv (deriv (R h)) (f x)/2 < 979/525

/-- All quantitative branch conclusions that precede the lower-slope test. -/
structure Control (p : Parameters) (T : ℝ → ℝ) (a ℓ r : ℝ) : Prop where
  domain : a ∈ Ioo ℓ r
  opt : CompleteArc p T a ℓ r
  bound : LowBound (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r
  branch : Branch (inverseBranch (R (p.fit T)) a) ℓ r
  slope : ∀ x ∈ Icc ℓ r, deriv (inverseBranch (R (p.fit T)) a) x ∈ Ioo (0:ℝ) 0.04164
  width : inverseBranch (R (p.fit T)) a r - inverseBranch (R (p.fit T)) a ℓ < 0.498
  diameter : Metric.diam (inverseBranch (R (p.fit T)) a '' Icc ℓ r) < 0.498
  risk : ∀ x ∈ Icc ℓ r, R (p.fit T) (inverseBranch (R (p.fit T)) a x) < 0.283
  variance : Source.variance p ℓ r < 5.75
  translated : signalVar p (inverseBranch (R (p.fit T)) a) ℓ r < 0.0102

theorem control (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : CompleteArc p T a ℓ r)
    (hb : LowBound (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r)
    (hx : a ∈ Ioo ℓ r) (he : inverseBranch (R (p.fit T)) a a = a)
    (hc : R (p.fit T) a < 0.22) (hl : a-ℓ ≤ 6.1) (hr : r-a ≤ 5.75)
    (hq : r-ℓ ≤ 8.30 ∨ 6.45 ≤ ℓ) :
    Control p T a ℓ r := by
  let f := inverseBranch (R (p.fit T)) a
  have h := hx.1.trans hx.2
  have hd (x : ℝ) (hx : x ∈ Icc ℓ r) := physical_branch ht (ha x hx).2 (ha x hx).1
  have hs (x : ℝ) (hx : x ∈ Icc ℓ r) : deriv f x ∈ Ioo (0:ℝ) 0.04164 :=
    ⟨(hd x hx).2.2.1,(sharp_thresholds (hd x hx).2.2.1 (hd x hx).2.2.2).2.mpr (hb x hx)⟩
  have hf : Branch f ℓ r := by
    refine ⟨fun x hx => (hd x hx).2.1.continuousAt.continuousWithinAt,fun x hx => ?_⟩
    have hh := Ioo_subset_Icc_self hx
    exact ⟨(hd x hh).2.1.differentiableAt,(hs x hh).1.le,(hs x hh).2.le.trans (by norm_num)⟩
  have hw : f r-f ℓ < 0.498 := by
    linarith only [(hf.difference le_rfl le_rfl h.le).2,hl,hr]
  obtain ⟨hV,hU⟩ := variance_pair hp h hf hq
  exact ⟨hx,ha,hb,hf,hs,hw,(arc_diameter hf h).trans_lt hw,
    fun _ hh => branch_risk ht hf (fun z hz => (ha z hz).1)
      (Ioo_subset_Icc_self hx) he hc hl hr hh,hV,hU⟩

/-- No additional variance, diameter, endpoint or row hypotheses are needed. -/
theorem Control.complete_iff (h : Control p T a ℓ r) (ht : T ∈ p.canonical) :
    BranchResult p (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r ↔
      HighBound (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ r := by
  constructor
  · intro hh
    exact (floor_iff ht h.opt).mp fun x hx => (hh.slope _ hx).1
  intro hh
  have hl := (floor_iff ht h.opt).mpr hh
  exact ⟨fun _ hx => ⟨hl _ hx,(h.slope _ hx).2⟩,
    fun _ hx => ⟨hl _ hx,(h.slope _ hx).2.trans (by norm_num)⟩,
    h.width,h.diameter,h.risk,h.variance,h.translated⟩

/-- Central and first exterior pieces have sufficient *lower* curvature
    already. The 2.15 width bound suffices before any entry tests. -/
theorem local_control (ht : T ∈ p.canonical) (hp : p.σ=5)
    (ha : Center (R (p.fit T)) a) (hm : R (p.fit T) a < 0.16)
    (hL : a-ℓ ∈ Ioo (2.5:ℝ) 4) (hq : r-a ∈ Ioo (2.15:ℝ) 4.15)
    (hl : ∀ x ∈ Icc ℓ a, BranchData (R (p.fit T)) a x)
    (hr : ∀ x ∈ Icc a r, BranchData (R (p.fit T)) a x)
    (h : Regular (R (p.fit T)) a ℓ r) :
    Control p T a ℓ r := by
  have hd (x : ℝ) (hx : x ∈ Icc ℓ r) : BranchData (R (p.fit T)) a x := by
    rcases le_total x a with he|he
    · exact hl x ⟨hx.1,he⟩
    exact hr x ⟨he,hx.2⟩
  exact control ht hp (fun x hx => ⟨(hd x hx).1,(hd x hx).2.1⟩)
    (fun x hx => lt_trans (by norm_num) (h x hx).2.2.1)
    ⟨by linarith only [hL.1],by linarith only [hq.1]⟩ (center_value ht ha)
    (by linarith only [hm]) (by linarith only [hL.2]) (by linarith only [hq.2])
    (Or.inl (by linarith only [hL.2,hq.2]))

end Wits.Gaussian.V14.Adjacent.OneSided

end
end

-- V14SlopeLater 6f2ec7a4d1590de99b4b05776f8d642ff591371579673bf7d12e5209fb0a9da3
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided
open Parameters Transfer Central Local Local.Low Trace Packet PacketEstimate
open Outer Outer.Debit Outer.Debit.Late
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option Elab.async false
variable {p : Parameters} {T h f : ℝ → ℝ}
variable {x y t s r a b ℓ : ℝ}

open Saving.Near
variable {q : ℝ}

open Wits.Dual

theorem inverse_interior (ht : T ∈ p.canonical) (hc : ContinuousOn f (Icc ℓ r))
    (ho : ∀ y ∈ Icc ℓ r, Opt 0.04 (R (p.fit T)) y (f y))
    (hb : LowBound (p.fit T) f ℓ r) (hx : x ∈ Ioo ℓ r) :
    HasDerivAt f (0.04/(0.04+deriv (deriv (R (p.fit T))) (f x)/2)) x := by
  let g := R (p.fit T)
  let d := deriv (deriv g) (f x)
  have hm : 23959/26025 < d/2 := hb _ (Ioo_subset_Icc_self hx)
  have hp : 0 < 1+(2*0.04)⁻¹*d := by linarith
  have hd : HasDerivAt (inverseState 0.04 g) (1+(2*0.04)⁻¹*d) (f x) :=
    (hasDerivAt_id' (f x)).add (((actual ht).diff₂ (f x)).hasDerivAt.const_mul _)
  have he : ∀ᶠ y in 𝓝 x, inverseState 0.04 g (f y)=y := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    have hh := Wits.stationary (ho _ hy) ((actual ht).diff (f y)).hasDerivAt
    unfold inverseState g
    linarith only [hh]
  have hc' := hc.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have ht' := hd.of_local_left_inverse hc' hp.ne' he
  change HasDerivAt f (0.04/(0.04+d/2)) x
  convert ht' using 1
  have hn : 0 < 0.04+d/2 := by linarith
  rw [div_eq_iff hn.ne', ← div_eq_inv_mul, eq_div_iff hp.ne']
  ring

theorem actual_arc (ht : T ∈ p.canonical) (hc : ContinuousOn f (Icc ℓ r))
    (ho : ∀ y ∈ Icc ℓ r, Opt 0.04 (R (p.fit T)) y (f y))
    (hb : LowBound (p.fit T) f ℓ r) :

    Branch f ℓ r := by
  refine ⟨hc,fun x hx => ?_⟩
  have hd := inverse_interior ht hc ho hb hx
  have hm := hb x (Ioo_subset_Icc_self hx)
  have hp : 0 < 0.04+deriv (deriv (R (p.fit T))) (f x)/2 := by linarith only [hm]
  refine ⟨hd.differentiableAt,?_,?_⟩
  · rw [hd.deriv]
    exact (div_pos (by norm_num) hp).le
  rw [hd.deriv,div_le_iff₀ hp]
  linarith only [hm]

theorem later_complete (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (ho : Reach T (R (p.fit T)) a q)
    (hl : 6.45 ≤ ℓ) (hb : LowBound (p.fit T) (arc T a q) ℓ (a+q)) :
    let G := inverseBranch (R (p.fit T)) a
    EqOn G (arc T a q) (Icc ℓ (a+q)) ∧ Control p T a ℓ (a+q) := by
  let F := arc T a q
  let G := inverseBranch (R (p.fit T)) a
  have ha : a ∈ Ioo ℓ (a+q) :=
    ⟨by linarith only [(limits a).1,hi.length.1],by linarith only [ho.lower]⟩
  have hA := Ioo_subset_Icc_self ha
  obtain ⟨hc,he,hf⟩ := entered_arc ht hk hi ho
  have hn := actual_arc ht hc hf hb
  have hL := hi.length.2.trans (limits a).2.1
  have hq : a+q-a ≤ 5.75 := by linarith only [ho.upper]
  have hh : F '' Icc ℓ (a+q) ⊆ low (R (p.fit T)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (branch_risk ht hn hf hA he hi.risk hL hq hx).trans (by norm_num)
  have ho' (x : ℝ) (hx : x ∈ Icc ℓ (a+q)) : F x ∈ basin (R (p.fit T)) a :=
    (isPreconnected_Icc.image F hc).subset_connectedComponentIn ⟨a,hA,he⟩ hh (mem_image_of_mem F hx)
  have hd : EqOn G F (Icc ℓ (a+q)) := fun _ hx =>
    (physical_branch ht (ho' _ hx) (hf _ hx)).1
  refine ⟨hd,control ht hp ?_ ?_ ha ((hd hA).trans he) hi.risk hL hq (Or.inr hl)⟩
  · intro x hx
    change Opt 0.04 (R (p.fit T)) x (G x) ∧ G x ∈ basin (R (p.fit T)) a
    rw [hd hx]
    exact ⟨hf _ hx,ho' _ hx⟩
  intro x hx
  change 23959/26025 < deriv (deriv (R (p.fit T))) (G x)/2
  rw [hd hx]
  exact hb _ hx

theorem later_jump (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (ho : Reach T (R (p.fit T)) a q)
    (hl : 6.45 ≤ ℓ) (hb : LowBound (p.fit T) (arc T a q) ℓ (a+q))
    (hq : 2.30 ≤ q) (hj : 4.2 < T (a+q)-leftSignal T (a+q))
    (hR : R (p.fit T) (T (a+q)) ≤ 0.22) :
    4.6 < T (a+q)-leftSignal T (a+q) := by
  have h₀ : ℓ < a+q := by linarith only [(limits a).1,hi.length.1,hq]
  have hl' := left_mem_Icc.mpr h₀.le
  have hr' := right_mem_Icc.mpr h₀.le
  obtain ⟨he,h⟩ := later_complete ht hk hp hi ho hl hb
  obtain ⟨_,_,hf⟩ := entered_arc ht hk hi ho
  have hf' := hf _ hr'
  have hw := h.width
  rw [he hr',he hl'] at hw
  rw [arc,if_pos rfl] at hf' hw
  exact big_jump ht hk (hf _ hl') hf' hj.le hw
    (actual_fraction hp (show 10 ≤ a by linarith only [hi.first])
      ((limits a).1.trans hi.length.1) (by linarith only [hq])) hR

theorem actual_curvature (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (ho : Reach T (R (p.fit T)) a q)
    (hl : LowerTests (centeredArc T a q) (centeredGrad (p.fit T) a) (boundSlope a) (a-ℓ) q) :
    LowBound (p.fit T) (arc T a q) ℓ (a+q) := by
  have hb := (iteration (centered_row ht hk hi ho) (hi.length.2.trans (limits a).2.1)
    ho.upper (input_bound ht hk hi ho) hl).2
  intro x hx
  have hd := hb (x-a) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  rw [(grad_deriv ht _ _).deriv,centeredArc,show a+(x-a)=x by ring,
    show a+(arc T a q x-a)=arc T a q x by ring] at hd
  exact lt_of_lt_of_le (by norm_num) hd
end Wits.Gaussian.V14.Adjacent.OneSided

end
end
