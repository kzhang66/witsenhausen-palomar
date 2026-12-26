/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP58WideCosts_T

@[expose] public section

-- V14OuterE22Centered.lean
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

def lik (x v : ℝ) := Real.exp (v*x-v^2/2)
def den (p : Parameters) (f : ℝ → ℝ) (a b x : ℝ) :=
  (∫ t in Ioc a b, lik x (fluctuation p f a b t) ∂p.source)/Source.mass p a b
def num (p : Parameters) (f : ℝ → ℝ) (a b x : ℝ) :=
  (∫ t in Ioc a b, fluctuation p f a b t * lik x (fluctuation p f a b t) ∂p.source)/Source.mass p a b

theorem centered_integral (p : Parameters) (hab : a < b) (hf : Branch f a b) (x d : ℝ) :
    (∫ t in Ioc a b, (1+fluctuation p f a b t*x)+d*(fluctuation p f a b t)^2 ∂p.source) /
      Source.mass p a b = 1+d*signalVar p f a b := by
  let F := fluctuation p f a b
  have h₁ : IntegrableOn (fun t => 1+F t*x) (Ioc a b) p.source :=
    ctr_integrable p hf (fun w => 1+w*x) (by fun_prop)
  have h₂ : IntegrableOn (fun t => F t^2) (Ioc a b) p.source :=
    ctr_integrable p hf (fun w => w^2) (by fun_prop)
  have h₃ : IntegrableOn F (Ioc a b) p.source :=
    (hf.integrable p).sub (integrable_const _)
  change (∫ t in Ioc a b, (1+F t*x)+d*(F t)^2 ∂p.source)/_ = _
  rw [integral_add h₁ (h₂.const_mul _),integral_const_mul,
    integral_add (integrable_const _) (h₃.mul_const _),integral_mul_const,
    show (∫ t in Ioc a b, F t ∂p.source) = 0 from fluctuation_zero p hab hf,
    zero_mul,add_zero,setIntegral_const,smul_eq_mul,mul_one,add_div]
  change Source.mass p a b/Source.mass p a b + _ = _
  rw [div_self (Source.pos _ hab).ne',mul_div_assoc]
  rfl

theorem den_lower (p : Parameters) (hab : a < b) (hf : Branch f a b) (x : ℝ) :
    1-signalVar p f a b/2 ≤ den p f a b x := by
  rw [show 1-signalVar p f a b/2 = 1+(-0.5)*signalVar p f a b by ring,
    ←centered_integral p hab hf x]
  refine div_le_div_of_nonneg_right ?_ (Source.pos _ hab).le
  refine integral_mono_ae (ctr_integrable p hf (fun v => 1+v*x+(-0.5)*v^2) (by fun_prop))
    (ctr_integrable p hf (lik x) (by unfold lik;fun_prop)) ?_
  filter_upwards with t
  exact le_trans (le_of_eq (by ring)) (Real.add_one_le_exp _)

theorem den_upper (p : Parameters) (hab : a < b) (hf : Branch f a b) (hd : b-a ≤ 10)
    (hv : signalVar p f a b ≤ 0.0012) (x : ℝ) : den p f a b x ≤ A |x| := by
  have hc : 0 ≤ coeff x := by
    unfold coeff
    exact div_nonneg (by linarith only [Real.add_one_le_exp (0.42*|x|)]) (sq_nonneg _)
  refine le_trans (b:=1+coeff x*signalVar p f a b) ?_ ?_
  · rw [←centered_integral p hab hf x]
    refine div_le_div_of_nonneg_right ?_ (Source.pos _ hab).le
    refine integral_mono_ae (ctr_integrable p hf (lik x) (by unfold lik;fun_prop))
      (ctr_integrable p hf (fun v => 1+v*x+coeff x*v^2) (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact exponential (fluctuation_bound p hab hf hd (Ioc_subset_Icc_self ht)) x
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hc))
    (le_of_eq (by unfold coeff A;ring))

theorem var_small (hp : p.σ = 5) (ha : 31.90 ≤ a) (hab : a < b) (hf : Branch f a b) :
    signalVar p f a b < 0.0012 := by
  have h₀ : 0 < a := by linarith only [ha]
  have he := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) ha)
    (by norm_num : (0:ℝ) ≤ 0.042)
  exact (fluctuation_var hp h₀ hab hf).trans_lt
    ((pow_le_pow_left₀ (by positivity) he 2).trans_lt (by norm_num))
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Tilt.lean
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

theorem weight_linear (hv : |v| ≤ 0.42) :
    |v*lik 0 v-v| ≤ 0.21*v^2 := by
  have h₀ : 0 ≤ 1-lik 0 v := by
    unfold lik
    rw [mul_zero,zero_sub,sub_nonneg,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have h₁ : 1-lik 0 v ≤ v^2/2 := by
    unfold lik
    linarith only [Real.add_one_le_exp (v*0-v^2/2)]
  rw [show v*lik 0 v-v= -(v*(1-lik 0 v)) by ring,abs_neg,abs_mul,abs_of_nonneg h₀]
  exact (mul_le_mul hv h₁ h₀ (by norm_num)).trans_eq (by ring)

theorem num_bound (p : Parameters) (hab : a < b) (hf : Branch f a b) (hd : b-a ≤ 10) :
    |num p f a b 0| ≤ 0.21*signalVar p f a b := by
  let F := fluctuation p f a b
  have hi : IntegrableOn F (Ioc a b) p.source :=
    (hf.integrable p).sub (integrable_const _)
  have hq : IntegrableOn (fun t => F t^2) (Ioc a b) p.source :=
    ctr_integrable p hf (fun w => w^2) (by fun_prop)
  have hl : IntegrableOn (fun t => F t*lik 0 (F t)) (Ioc a b) p.source :=
    ctr_integrable p hf (fun w => w*lik 0 w) (by unfold lik;fun_prop)
  have hh : |∫ t in Ioc a b, F t*lik 0 (F t)-F t ∂p.source| ≤
      ∫ t in Ioc a b, 0.21*(F t)^2 ∂p.source := by
    rw [←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hq.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact weight_linear (fluctuation_bound p hab hf hd (Ioc_subset_Icc_self ht))
  rw [integral_sub hl hi,show (∫ t in Ioc a b, F t ∂p.source) = 0 from
    fluctuation_zero p hab hf,sub_zero,integral_const_mul] at hh
  rw [num,abs_div,abs_of_pos (Source.pos p hab),signalVar,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (Source.pos _ hab).le

theorem increasing_num (p : Parameters) (hf : Branch f a b) (hab : a < b)
    (hx : v ≤ w) : num p f a b v ≤ num p f a b w := by
  have hi (x : ℝ) := ctr_integrable p hf (fun t => t*lik x t) (by unfold lik;fun_prop)
  apply div_le_div_of_nonneg_right _ (Source.pos _ hab).le
  apply integral_mono_ae (hi v) (hi w)
  filter_upwards with t
  rcases le_total 0 (fluctuation p f a b t) with h|h
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hx h) _)) h
  exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr
    (sub_le_sub_right (mul_le_mul_of_nonpos_left hx h) _)) h

theorem earlier_mean (hp : p.σ = 5) (ha : 31.90 ≤ a) (hab : a < b)
    (hf : Branch f a b) (hd : b-a ≤ 10) (hx : 0 ≤ x) :
    num p f a b (-x) / den p f a b (-x) ≤ 0.0004 := by
  have hs := var_small hp ha hab hf
  have hh := (abs_le.mp (num_bound p hab hf hd)).2
  have hu := increasing_num p hf hab (neg_nonpos.mpr hx)
  have hl := den_lower p hab hf (-x)
  rw [div_le_iff₀ (by linarith only [hl,hs])]
  linarith only [hs,hh,hu,hl]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Integral.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters Trace
variable {p : Parameters} {T f h : ℝ → ℝ} {a c μ z w : ℝ}

theorem split_int {k : ℝ → ℝ} (hi : Integrable k p.source) (ha : a < c) :
    (∫ x, k x ∂p.source) = (∫ x in Iic a, k x ∂p.source) +
      (∫ x in Ioc a c, k x ∂p.source) + (∫ x in Ioi c, k x ∂p.source) := by
  have hl : Disjoint (Iic a) (Ioc a c) :=
    disjoint_left.mpr fun _ hx hy => not_lt.mpr hx hy.1
  have hr : Disjoint (Iic c) (Ioi c) :=
    disjoint_left.mpr fun _ hx hy => not_lt.mpr (mem_Iic.mp hx) (mem_Ioi.mp hy)
  rw [←setIntegral_union hl measurableSet_Ioc hi.integrableOn hi.integrableOn,
    Iic_union_Ioc_eq_Iic ha.le,
    ←setIntegral_union hr measurableSet_Ioi hi.integrableOn hi.integrableOn,
    show Iic c ∪ Ioi c = univ from eq_univ_iff_forall.mpr (fun x => le_or_gt x c),setIntegral_univ]

theorem weight_eq (μ z w v : ℝ) : term μ z w v = (μ-v-w)*lik z (v-μ) := by
  rw [term_exp,lik]
  congr 1
  · ring
  · congr 1;ring

theorem nonneg_int (ht : Remote.Policy p T h) :
    0 ≤ (∫ x, term μ z w (T x) ∂p.source) ↔ h (μ+z) ≤ μ-w := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  rw [(term_formula ht.adm.sig _ _ _).2,←ht.fit,le_div_iff₀ (Wpos _ _),zero_mul,
    ←zero_mul (Z (p.source.map T) (μ+z)),mul_le_mul_iff_of_pos_right (Zpos _ _),sub_nonneg]

theorem ae_branch (p : Parameters) (he : EqOn T f (Ioo a c)) :
    T =ᵐ[p.source.restrict (Ioc a c)] f := by
  have hn : ∀ᵐ x ∂p.source, x ≠ c := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hn] with x hx hx'
  exact he ⟨hx.1,lt_of_le_of_ne hx.2 hx'⟩

theorem integral_lik (p : Parameters) (ha : a < c) (he : EqOn T f (Ioo a c)) (z : ℝ) :
    (∫ x in Ioc a c, lik z (T x-intervalMean p f a c) ∂p.source) =
      Source.mass p a c * den p f a c z := by
  rw [den,mul_div_cancel₀ _ (Source.pos _ ha).ne']
  apply integral_congr_ae
  filter_upwards [ae_branch p he] with x hx
  rw [hx];rfl

theorem integral_num (p : Parameters) (ha : a < c) (he : EqOn T f (Ioo a c)) (z : ℝ) :
    (∫ x in Ioc a c, (T x-intervalMean p f a c)*lik z (T x-intervalMean p f a c) ∂p.source) =
      Source.mass p a c * num p f a c z := by
  rw [num,mul_div_cancel₀ _ (Source.pos _ ha).ne']
  apply integral_congr_ae
  filter_upwards [ae_branch p he] with x hx
  rw [hx];rfl

theorem lik_integrable (p : Parameters) (ht : Measurable T) (μ z : ℝ) :
    Integrable (fun x => lik z (T x-μ)) p.source := by
  apply ((term_formula ht μ z 0).1.sub (term_formula ht μ z 1).1).congr
  filter_upwards with x
  simp only [Pi.sub_apply,weight_eq]
  ring

theorem moment_integrable (p : Parameters) (ht : Measurable T) (μ z : ℝ) :
    Integrable (fun x => (T x-μ)*lik z (T x-μ)) p.source := by
  apply (term_formula ht μ z 0).1.neg.congr
  filter_upwards with x
  simp only [Pi.neg_apply,weight_eq]
  ring
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

section
/-! The final partially observed branch in the terminal ranking test.
This proof uses only the preceding entire branch and the order of the
subsequent signal. No upper bound on the subsequent branch is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Wits.Gaussian.Trace
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 17000000
set_option Elab.async false
variable {p : Parameters} {T f h : ℝ → ℝ} {u H a c z v d b : ℝ}

theorem trace_suffix (hv : u ≤ v) (hH : 0 ≤ H) (hzH : 1 ≤ z*H) :
    -H ≤ term u (-z) H v := by
  have hp := mul_le_mul_of_nonneg_right hzH (sub_nonneg.mpr hv)
  have he := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (z*(v-u)+(v-u)^2/2)) hH
  rw [term_exp]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (z*(v-u)+(v-u)^2/2))
  rw [mul_assoc (u-H-v),←Real.exp_add,
    show -(u-v)* -z-(u-v)^2/2+(z*(v-u)+(v-u)^2/2)=0 by ring,Real.exp_zero,mul_one]
  linarith only [he,hp,mul_nonneg hH (sq_nonneg (v-u))]

theorem trace_variance (hp : p.σ=5) (ha : 31.59 ≤ a)
    (hc : a < c) (hf : Branch f a c) : signalVar p f a c < 0.0012 := by
  have h₀ : 0 < a := by linarith only [ha]
  have he := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) ha)
    (by norm_num : (0:ℝ) ≤ 0.042)
  exact (fluctuation_var hp h₀ hc hf).trans_lt
    ((pow_le_pow_left₀ (by positivity) he 2).trans_lt (by norm_num))

theorem trace_likelihood (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hd : u-intervalMean p f a c=d) (z : ℝ) :
    0.9994*Real.exp (d*z-d^2/2)*Source.mass p a c ≤
      ∫ x in Ioc a c, lik (-z) (T x-u) ∂p.source := by
  have hD : 0.9994 ≤ den p f a c (d-z) := by
    linarith only [den_lower p hc hf (d-z),trace_variance hp ha hc hf]
  have heq : (fun x => lik (-z) (T x-u)) =
      (fun x => Real.exp (d*z-d^2/2)*lik (d-z) (T x-intervalMean p f a c)) := by
    funext x
    unfold lik
    rw [←Real.exp_add,←hd]
    congr 1
    ring
  rw [heq,integral_const_mul,integral_lik p hc he]
  rw [show 0.9994*Real.exp (d*z-d^2/2)*Source.mass p a c =
      Real.exp (d*z-d^2/2)*(Source.mass p a c*0.9994) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hD (Source.pos p hc).le) (Real.exp_pos _).le

theorem trace_left (ht : Remote.Policy p T h)
    (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d) :
    ∀ᵐ x ∂p.source.restrict (Iic c), d-0.42 ≤ u-T x := by
  have hh (x : ℝ) (hx : x ∈ Ioo a c) : d-0.42 ≤ u-T x := by
    have hu := (abs_le.mp (fluctuation_bound p hc hf hw (Ioo_subset_Icc_self hx))).2
    rw [he hx,←hd]
    unfold fluctuation at hu
    linarith only [hu]
  have hn : ∀ᵐ x ∂p.source, x ≠ c := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae hn] with x hx hn'
  have hx' : x < c := lt_of_le_of_ne hx hn'
  rcases lt_or_ge a x with hl|hl
  · exact hh x ⟨hl,hx'⟩
  obtain ⟨y,hy,hy'⟩ := exists_between hc
  exact (hh y ⟨hy,hy'⟩).trans (sub_le_sub_left
    (ordered p.Kpos (hl.trans_lt hy) (ht.opt _) (ht.opt _)) _)

theorem trace_terminal_point (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d)
    (ho : Opt (p.k^2) (R h) c u) (hH : 0 ≤ H) (hzH : 1 ≤ z*H) (h₀ : H ≤ d-0.42)
    (hb : H*Q p c ≤ (d-0.42-H)*(0.9994*Real.exp (d*z-d^2/2)*Source.mass p a c)) :
    H ≤ u-h (u-z) := by
  have hi := (term_formula (μ:=p.source) ht.adm.sig u (-z) H).1
  have hl := trace_left ht hc hf he hw hd
  have h₁ : 0 ≤ ∫ x in Iic a, term u (-z) H (T x) ∂p.source := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_mono (Measure.restrict_mono (Iic_subset_Iic.mpr hc.le) le_rfl) hl] with x hx
    rw [term_exp]
    exact mul_nonneg (by linarith only [h₀,hx]) (Real.exp_pos _).le
  have h₂ : H*Q p c ≤ ∫ x in Ioc a c, term u (-z) H (T x) ∂p.source := by
    refine hb.trans ((mul_le_mul_of_nonneg_left (trace_likelihood hp ha hc hf he hd z)
      (sub_nonneg.mpr h₀)).trans ?_)
    rw [←integral_const_mul]
    apply integral_mono_ae (((lik_integrable p ht.adm.sig u (-z)).const_mul _).integrableOn)
      hi.integrableOn
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Iic_self le_rfl) hl] with x hx
    rw [weight_eq]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right hx _) (Real.exp_pos _).le
  have h₃ : -H*Q p c ≤ ∫ x in Ioi c, term u (-z) H (T x) ∂p.source := by
    rw [mul_comm,Q,←smul_eq_mul,←setIntegral_const]
    apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioi
    intro x hx
    exact trace_suffix (ordered p.Kpos (mem_Ioi.mp hx) ho (ht.opt _)) hH hzH
  rw [sub_eq_add_neg u z,le_sub_comm,←nonneg_int ht,split_int hi hc]
  linarith only [h₁,h₂,h₃]

def floorWeight (b d z : ℝ) := 0.99449*b*Real.exp (d*z-d^2/2)
def traceHeight (b d z : ℝ) := (d-0.5)*floorWeight b d z/(1+floorWeight b d z)
def tracePaid (b d z : ℝ) :=
  if 1 ≤ z*traceHeight b d z then traceHeight b d z else 0

theorem trace_height_works (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d)
    (ho : Opt (p.k^2) (R h) c u) (hd' : 0.5 ≤ d) (hb : 0 ≤ b)
    (hb' : b*Q p c ≤ Source.mass p a c) (z : ℝ) :
    (tracePaid b d z)^2 ≤ (u-h (u-z))^2 := by
  have hB : 0 ≤ floorWeight b d z := by unfold floorWeight;positivity
  have hB' : 0 < 1+floorWeight b d z := by positivity
  have hH : 0 ≤ traceHeight b d z :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hd') hB) hB'.le
  have h₀ : traceHeight b d z ≤ d-0.5 := by
    rw [traceHeight,div_le_iff₀ hB',mul_add,mul_one]
    exact le_add_of_nonneg_left (sub_nonneg.mpr hd')
  have h₁ : traceHeight b d z = (d-0.5-traceHeight b d z)*floorWeight b d z := by
    have heq : traceHeight b d z*(1+floorWeight b d z) = (d-0.5)*floorWeight b d z :=
      div_mul_cancel₀ _ hB'.ne'
    linarith only [heq]
  unfold tracePaid
  split
  next hzp =>
    apply pow_le_pow_left₀ hH _ 2
    apply trace_terminal_point ht hp ha hc hf he hw hd ho hH hzp (by linarith only [h₀])
    calc
      _ = (d-0.5-traceHeight b d z)*(floorWeight b d z * Q p c) := by
        rw [←mul_assoc,←h₁]
      _ ≤ _ := by
        refine mul_le_mul (by linarith only) ?_ (mul_nonneg hB (Q_pos _ _).le)
          (by linarith only [h₀])
        unfold floorWeight
        rw [show 0.99449*b*Real.exp (d*z-d^2/2)*Q p c =
          0.99449*Real.exp (d*z-d^2/2)*(b*Q p c) by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
          hb' (mul_nonneg hb (Q_pos _ _).le) (by positivity)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact sq_nonneg _

theorem trace_floor_integral (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d)
    (ho : Opt (p.k^2) (R h) c u) (hd' : 0.5 ≤ d) (hb : 0 ≤ b)
    (hb' : b*Q p c ≤ Source.mass p a c) :
    (∫ z in Icc (-4.5:ℝ) (-1), (tracePaid b d (-z))^2 ∂gaussianReal 0 1) ≤ R h u := by
  letI : IsProbabilityMeasure (p.source.map T) :=
    (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hcont : Continuous h := by rw [ht.fit];exact post_cont _
  have hint := R_integrable hcont (by linarith only [p.hs] : 0 ≤ 2*p.σ) ht.recv u
  refine le_trans ?_ (setIntegral_le_integral (s:=Icc (-4.5:ℝ) (-1))
    hint (.of_forall fun _ => sq_nonneg _))
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hint.integrableOn ?_
  filter_upwards with z
  simpa only [sub_neg_eq_add] using
    trace_height_works ht hp ha hc hf he hw hd ho hd' hb hb' (-z)

end Wits.Gaussian.V14.Outer.Debit.Late

end
end

section
/-! Terminal trace-floor rectangles. The mesh in rank/terminal.hpp uses
spacing 0.01 on [1,4.5] and rounds log b down. Here arbitrary consecutive
subintervals and any certified lower bound for b are allowed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 17000000
set_option Elab.async false
variable {p : Parameters} {T f h : ℝ → ℝ} {u H a c x z v d b l r L U : ℝ}

def traceEdge (b L U l : ℝ) :=
  0.99449*b*Real.exp (min (L*(l-L/2)) (U*(l-U/2)))

def traceStep (b L U l : ℝ) :=
  let E := traceEdge b L U l
  let w := (L-0.5)*E/(1+E)
  if 1.00001 < l*w then w else 0

def traceBill (b L U l r : ℝ) :=
  (r-l)*((traceStep b L U l)^2*gaussianPDFReal 0 1 r)

theorem traceEdge_le (hb : 0 ≤ b) (hL : 0.5 ≤ L) (hd : d ∈ Icc L U)
    (hz : l ≤ z) : traceEdge b L U l ≤ floorWeight b d z := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 0.99449*b)
  apply Real.exp_le_exp.mpr
  have hs := mul_le_mul_of_nonneg_left hz (by linarith only [hd.1,hL] : 0 ≤ d)
  rcases le_total (L+d) (2*l) with h|h
  · exact (min_le_left _ _).trans (by
      linarith only [hs,mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr h)])
  exact (min_le_right _ _).trans (by
    linarith only [hs,mul_nonneg (sub_nonneg.mpr hd.2)
      (by linarith only [h,hd.1,hd.2] : 0 ≤ U+d-2*l)])

theorem traceStep_le (hb : 0 ≤ b) (hL : 0.5 ≤ L) (hd : d ∈ Icc L U)
    (hl : 0 ≤ l) (hz : l ≤ z) :
    (traceStep b L U l)^2 ≤ (tracePaid b d z)^2 := by
  have hE : 0 ≤ traceEdge b L U l := by unfold traceEdge;positivity
  have hs := traceEdge_le hb hL hd hz
  have hB := hE.trans hs
  let w := (L-0.5)*traceEdge b L U l/(1+traceEdge b L U l)
  have hw : 0 ≤ w :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hL) hE) (by positivity)
  have ht : w ≤ traceHeight b d z := by
    have hj : traceEdge b L U l/(1+traceEdge b L U l) ≤ floorWeight b d z/(1+floorWeight b d z) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hs]
    unfold w traceHeight
    rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul (sub_le_sub_right hd.1 _) hj (by positivity) (sub_nonneg.mpr (hL.trans hd.1))
  change (if 1.00001 < l*w then w else 0)^2 ≤ _
  split
  next h =>
    have hx : 1 ≤ z*traceHeight b d z :=
      le_trans (by linarith only [h] : 1 ≤ l*w) (mul_le_mul hz ht hw (hl.trans hz))
    rw [tracePaid,if_pos hx]
    exact pow_le_pow_left₀ hw ht 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact sq_nonneg _

theorem trace_density (hl : 0 ≤ l) (hx : x ∈ Ioc (-r) (-l)) :
    gaussianPDFReal 0 1 r ≤ gaussianPDFReal 0 1 x := by
  rw [normalize,normalize]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  apply Real.exp_le_exp.mpr
  have hh := pow_le_pow_left₀ (by linarith only [hl,hx.2] : 0 ≤ -x)
    (by linarith only [hx.1] : -x ≤ r) 2
  linarith only [hh]

inductive TraceGrid (b L U : ℝ) : ℝ → ℝ → ℝ → Prop
  | one {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) : TraceGrid b L U l r (traceBill b L U l r)
  | join {l r s v w : ℝ} (left : TraceGrid b L U l s v) (right : TraceGrid b L U s r w) :
    TraceGrid b L U l r (v+w)

theorem TraceGrid.ordered (h : TraceGrid b L U l r v) : l ≤ r := by
  induction h with
  | one _ hr => exact hr
  | join _ _ ih jh => exact ih.trans jh

theorem TraceGrid.sound (hg : TraceGrid b L U l r v) (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d) (ho : Opt (p.k^2) (R h) c u)
    (hL : 0.5 ≤ L) (hb : 0 ≤ b) (hb' : b*Q p c ≤ Source.mass p a c) (hbox : d ∈ Icc L U) :
    v ≤ R h u := by
  letI : IsProbabilityMeasure (p.source.map T) :=
    (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hcont : Continuous h := by rw [ht.fit];exact post_cont _
  let g := fun z => h (u+z)-u
  have hm : Measurable g := by unfold g;fun_prop
  have hi : Integrable (fun z => (0-g (0+z))^2) noise := by
    simpa [g,noise] using R_integrable hcont (by linarith only [p.hs] : 0 ≤ 2*p.σ) ht.recv u
  have hev : R h u = R g 0 := by simp [R,g]
  rw [hev,translated 0 hm]
  have hint := translated_int 0 hm hi
  refine le_trans ?_ (setIntegral_le_integral (s:=Ioc (-r) (-l)) hint
    (.of_forall fun _ => mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..)))
  induction hg with
  | @one l r hl hr =>
    rw [traceBill,show r-l=(-l)-(-r) by ring,←Real.volume_real_Ioc_of_le (neg_le_neg hr),
      ←smul_eq_mul,←setIntegral_const]
    apply setIntegral_mono_on (integrable_const _) hint.integrableOn measurableSet_Ioc
    intro x hx
    have hlx : l ≤ -x := by linarith only [hx.2]
    have ht' := trace_height_works ht hp ha hc hf he hw hd ho (hL.trans hbox.1) hb hb' (-x)
    rw [sub_neg_eq_add] at ht'
    rw [show 0-g x = u-h (u+x) by unfold g;ring]
    exact mul_le_mul ((traceStep_le hb hL hbox hl hlx).trans ht') (trace_density hl hx)
      (gaussianPDFReal_nonneg ..) (sq_nonneg _)
  | @join l r s v w left right ih jh =>
    rw [←Ioc_union_Ioc_eq_Ioc (neg_le_neg right.ordered) (neg_le_neg left.ordered),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn,add_comm v w]
    exact add_le_add jh ih

end Wits.Gaussian.V14.Outer.Debit.Late

end
end
