/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP61TailEnvelope_M
public import WitsBenchmark.V14OuterCharge

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Wits.Gaussian.Trace
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T h : ℝ → ℝ} {μ z s y r c δ K J u M a A w : ℝ}

def Paid (p : Parameters) (T : ℝ → ℝ) (μ s δ K : ℝ) (E : Set ℝ) :=
  ∃ b : ℝ → ℝ, Integrable b noise ∧ (∫ z, b z ∂noise) ≤ K ∧
    ∀ᵐ z ∂noise, ∀ D, δ ≤ D → (∫ t in E, pulseWeight T μ (z+s) t ∂p.source) ≤ D →
      (∫ t in E, pulseBill T μ s (z+s) t ∂p.source) ≤ b z*D

theorem charge (E : Set ℝ) (ht : Measurable T) (hδ : 0 < δ) (hK : 0 < K) (hM : 0 ≤ M)
    (h : M*(p.source.restrict E).real univ ≤ K^2*δ)
    (hw : ∀ᵐ t ∂p.source.restrict E, (T t-μ-s)^4*Real.exp (a^2-(a-s)*(T t-μ)) ≤ M) :
    Paid p T μ s δ K E :=
  tail_envelope (v:=fun t => T t-μ) (p.source.restrict E) (ht.sub measurable_const)
    hK hδ hM h hw (fun z => (weight_int p ht μ (z+s)).integrableOn)

theorem risk_from_shares (ht : Remote.Policy p T h) (hr : r<c) (hδ : 0<δ)
    (hL : Paid p T μ s δ K (Iic r)) (hR : Paid p T μ s δ J (Ioi c))
    {b : ℝ → ℝ} (hb : Integrable (fun z => b z ^ 2) noise)
    (hinner : ∀ z,
      δ ≤ (∫ t in Ioc r c, pulseWeight T μ (z+s) t ∂p.source) ∧
      |∫ t in Ioc r c, pulseBias T μ s (z+s) t ∂p.source| ≤
        b z*(∫ t in Ioc r c, pulseWeight T μ (z+s) t ∂p.source)) :
    R h (μ+s) ≤ K+(∫ z, b z ^ 2 ∂noise)+J := by
  obtain ⟨bL,hiL,hkL,heL⟩ := hL
  obtain ⟨bR,hiR,hkR,heR⟩ := hR
  calc R h (μ+s)
    _ ≤ ∫ z, bL z + b z ^ 2 + bR z ∂noise := by
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((hiL.add hb).add hiR)
      filter_upwards [heL,heR] with z hzL hzR
      obtain ⟨hd,hw⟩ := hinner z
      let y := μ+s-h (μ+(z+s))
      let D := ∫ t, pulseWeight T μ (z+s) t ∂p.source
      have hbound (E : Set ℝ) :
          (∫ t in E, pulseWeight T μ (z+s) t ∂p.source) ≤ D :=
        setIntegral_le_integral (weight_int p ht.adm.sig μ (z+s)) (.of_forall fun _ => (Real.exp_pos _).le)
      have hlow := hd.trans (hbound _)
      have h1 := (share_below p ht.adm.sig μ s (z+s) y (Iic r)).trans
        (hzL D hlow (hbound _))
      have h2 := (share_interior p ht.adm.sig _ y hw).trans
        (mul_le_mul_of_nonneg_left (hbound _) (sq_nonneg _))
      have h3 := (share_below p ht.adm.sig μ s (z+s) y (Ioi c)).trans
        (hzR D hlow (hbound _))
      have he := share_exact (μ:=μ) (s:=s) (z:=z+s) (y:=y) ht rfl
      rw [split_int (share_int p ht.adm.sig μ s (z+s) y) hr] at he
      change (μ+s-h (μ+s+z))^2 ≤ bL z+b z^2+bR z
      rw [show μ+s+z=μ+(z+s) by ring]
      apply le_of_mul_le_mul_right _ (hδ.trans_le hlow)
      rw [add_mul,add_mul]
      exact he.ge.trans (add_le_add (add_le_add h1 h2) h3)
    _ ≤ _ := by
      have hi : Integrable (fun z => bL z + b z ^ 2) noise := hiL.add hb
      rw [integral_add hi hiR,integral_add hiL hb]
      exact add_le_add (add_le_add hkL le_rfl) hkR

end Wits.Gaussian.V14.Outer.Debit.Late
end
/-! Uniform estimates for the bias and denominator on two successive branches. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T f h : ℝ → ℝ} {μ z s y r c δ K J u M a A w x v b : ℝ}

theorem exp_below_nat {n : ℕ} (hx : x ≤ n)
    (hb : (2.7182818286:ℝ)^n ≤ b*(n-x+1)) : Real.exp x ≤ b := by
  apply le_of_mul_le_mul_right _ (by linarith only [hx] : 0 < (n:ℝ)-x+1)
  have hi := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n
  rw [←Real.exp_nat_mul,mul_one] at hi
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((n:ℝ)-x)) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,show x+((n:ℝ)-x) = n by ring]
  exact hi.trans hb

theorem pulse_small_coeff (hx : |x| ≤ 1.35) : coeff x ≤ 6 := by
  have hp := abs_nonneg x
  have he : Real.exp (0.42*|x|) ≤ 2 := exp_below_nat (n:=1)
    (by norm_num; linarith only [hx]) (by norm_num; linarith only [hx])
  rw [coeff,div_le_iff₀ (by norm_num)]
  linarith only [he,hp]

theorem pulse_mid_coeff (hx : |x| ≤ 4.65) : coeff x ≤ 40 := by
  have hp := abs_nonneg x
  have he : Real.exp (0.42*|x|) ≤ 8 := exp_below_nat (n:=2)
    (by norm_num; linarith only [hx]) (by norm_num; linarith only [hx])
  rw [coeff,div_le_iff₀ (by norm_num)]
  linarith only [he,hp]

theorem pulse_far_coeff (hx : |x| ≤ 6.83) : coeff x ≤ 81 := by
  have hp := abs_nonneg x
  have he : Real.exp (0.42*|x|) ≤ 15.28+0.42*|x| := by
    apply exp_below_nat (n:=3)
    · norm_num; linarith only [hx]
    norm_num
    linarith only [mul_nonneg (sub_nonneg.mpr hx) hp,hx]
  rw [coeff,div_le_iff₀ (by norm_num)]
  linarith only [he]

theorem pulse_expansion (hv : |v| ≤ 0.42) (hx : |x| ≤ A)
    (hc : coeff x ≤ K) (hk : 0 ≤ K) :
    |v*lik x v-v| ≤ (A+0.21+0.42*K)*v^2 := by
  have hp := (abs_le.mp hv)
  have hq := (abs_le.mp hx)
  have hu : lik x v ≤ 1+v*x+K*v^2 :=
    (exponential hv x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))
  have hl : v*x-v^2/2+1 ≤ lik x v := Real.add_one_le_exp _
  have ht := mul_le_mul_of_nonneg_right hq.2 (sq_nonneg v)
  have hs := mul_le_mul_of_nonneg_right hq.1 (sq_nonneg v)
  have hn := mul_nonneg hk (sq_nonneg v)
  apply abs_le.mpr
  rcases le_total 0 v with h|h
  · constructor
    · linarith only [mul_le_mul_of_nonneg_left hl h,hs,
        mul_le_mul_of_nonneg_right hp.2 (sq_nonneg v),hn]
    linarith only [mul_le_mul_of_nonneg_left hu h,ht,
      mul_le_mul_of_nonneg_right hp.2 hn,sq_nonneg v]
  constructor
  · linarith only [mul_le_mul_of_nonpos_left hu h,hs,
      mul_le_mul_of_nonneg_right hp.1 hn,sq_nonneg v]
  linarith only [mul_le_mul_of_nonpos_left hl h,ht,
    mul_le_mul_of_nonneg_right hp.1 (sq_nonneg v),hn]

theorem pulse_num (p : Parameters) (hab : a < b) (hf : Branch f a b) (hd : b-a ≤ 10)
    (hx : |x| ≤ A) (hc : coeff x ≤ K) (hk : 0 ≤ K) :
    |num p f a b x| ≤ (A+0.21+0.42*K)*signalVar p f a b := by
  let F := fluctuation p f a b
  have hi : IntegrableOn F (Ioc a b) p.source :=
    (hf.integrable p).sub (integrable_const _)
  have hq : IntegrableOn (fun t => F t^2) (Ioc a b) p.source :=
    ctr_integrable p hf (fun w => w^2) (by fun_prop)
  have hl : IntegrableOn (fun t => F t*lik x (F t)) (Ioc a b) p.source :=
    ctr_integrable p hf (fun w => w*lik x w) (by unfold lik;fun_prop)
  have hh : |∫ t in Ioc a b, F t*lik x (F t)-F t ∂p.source| ≤
      ∫ t in Ioc a b, (A+0.21+0.42*K)*(F t)^2 ∂p.source := by
    rw [←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hq.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact pulse_expansion (fluctuation_bound p hab hf hd (Ioc_subset_Icc_self ht)) hx hc hk
  rw [integral_sub hl hi,show (∫ t in Ioc a b, F t ∂p.source) = 0 from
    fluctuation_zero p hab hf,sub_zero,integral_const_mul] at hh
  rw [num,abs_div,abs_of_pos (Source.pos p hab),signalVar,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (Source.pos _ hab).le

theorem pulse_den (p : Parameters) (hab : a < b) (hf : Branch f a b) (hd : b-a ≤ 10)
    (hv : signalVar p f a b ≤ 0.002) (hx : |x| ≤ 6.83) : den p f a b x ≤ 1.162 := by
  refine le_trans (b:=1+81*signalVar p f a b) ?_ (by linarith only [hv])
  rw [←centered_integral p hab hf x]
  refine div_le_div_of_nonneg_right ?_ (Source.pos _ hab).le
  refine integral_mono_ae (ctr_integrable p hf (lik x) (by unfold lik;fun_prop))
    (ctr_integrable p hf (fun v => 1+v*x+81*v^2) (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (exponential (fluctuation_bound p hab hf hd (Ioc_subset_Icc_self ht)) x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (pulse_far_coeff hx) (sq_nonneg _)))

theorem pulse_var (hp : p.σ = 5) (ha : 23.55 ≤ a) (hab : a < b) (hf : Branch f a b) :
    signalVar p f a b ≤ 0.002 := by
  have h₀ : 0 < a := by linarith only [ha]
  have he := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) ha)
    (by norm_num : (0:ℝ) ≤ 0.042)
  exact (fluctuation_var hp h₀ hab hf).trans
    ((pow_le_pow_left₀ (by positivity) he 2).trans (by norm_num))

end Wits.Gaussian.V14.Outer.Debit.Late
end
/-! Gaussian mass estimates for the shifted query. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Central
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {r a c : ℝ}

theorem query_density (hp : p.σ=5) (ha : a ∈ Icc (31.59:ℝ) 32.36) :
    5e-11 ≤ dens p a := by
  have he := exp_floor (-42000000) 720000 (by decide +kernel)
  have hq : (0.00000000072:ℝ) ≤ Real.exp (-(a^2)/50) := by
    refine le_trans ?_ (he.trans (Real.exp_le_exp.mpr ?_))
    · norm_num
    push_cast
    linarith only [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 32.36+a by linarith only [ha.1])]
  rw [dens_eq hp]
  exact le_trans (by norm_num) (mul_le_mul (div_le_div_of_nonneg_right Gap.Lift.normal_low.le
    (by norm_num)) hq (by norm_num) (by positivity))

theorem query_mills (hp : p.σ=5) (ha : 31.59 ≤ a) (hw : 5.8 ≤ c-a) :
    24.99*dens p a ≤ (a+0.8)*Source.mass p a c := by
  have hc : a<c := by linarith only [hw]
  have ha' : 0<a := by linarith only [ha]
  have he := gaussian_excess hp ha' hc.le
  have hi : Integrable (fun t : ℝ => t) (p.source.restrict (Ioc a c)) :=
    ((show Continuous (fun t : ℝ => t) by fun_prop).integrableOn_Icc
      (μ:=p.source)).mono_set Ioc_subset_Icc_self
  have hd (t : ℝ) : HasDerivAt (fun y => (-25)*dens p y) (t*dens p t) t := by
    convert (source_d hp t).const_mul (-25) using 1
    ring
  have hcont := continuous_dens hp
  have hint : IntervalIntegrable (fun t => t*dens p t) volume a c :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [integral_sub hi (integrable_const _),setIntegral_const,smul_eq_mul,
    integrate_density p _ hc.le,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      hint] at he
  have hv : 25/a ≤ 0.8 := (div_le_iff₀ ha').mpr (by linarith only [ha])
  have hlow : 2500 ≤ Real.exp ((2*a*(c-a)+(c-a)^2)/50) := by
    have hu := exp_floor 16000000 2900000000000000000 (by decide +kernel)
    refine le_trans ?_ (hu.trans (Real.exp_le_exp.mpr ?_))
    · norm_num
    push_cast
    linarith only [mul_le_mul ha hw (by norm_num) ha'.le,
      pow_le_pow_left₀ (by norm_num) hw 2]
  have hdens := dens_change hp a (c-a)
  rw [show a+(c-a)=c by ring,neg_div,Real.exp_neg] at hdens
  have hfinal : 2500*dens p c ≤ dens p a := by
    refine (mul_le_mul_of_nonneg_right hlow (show 0 ≤ dens p c from gaussianPDFReal_nonneg ..)).trans_eq ?_
    rw [hdens,←mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne',one_mul]
  unfold Source.mass
  linarith only [he,mul_le_mul_of_nonneg_left hv (measureReal_nonneg (μ:=p.source)
    (s:=Ioc a c)),hfinal]

theorem query_mass (hp : p.σ=5) (ha : a ∈ Icc (31.59:ℝ) 32.36) (hw : 5.8 ≤ c-a) :
    3e-11 ≤ Source.mass p a c := by
  have hc : a<c := by linarith only [hw]
  linarith only [query_density hp ha,query_mills hp ha.1 hw,
    mul_le_mul_of_nonneg_right ha.2 (Source.pos p hc).le]

theorem previous_density (hp : p.σ=5) (ha : a ≤ 32.36) (hr : r<a)
    (hw : a-r ≤ 8.04) : dens p r ≤ 9083*dens p a := by
  have h0 : (0:ℝ) ≤ dens p r := gaussianPDFReal_nonneg ..
  have hi : -(9.114144:ℝ) ≤ -(2*r*(a-r)+(a-r)^2)/50 := by
    have h2 := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hr.le)
    have h3 := mul_nonneg (sub_nonneg.mpr hw)
      (show 0 ≤ (64.72-8.04)-(a-r) by linarith only [hw])
    linarith only [h2,h3]
  have hL : (0.000110096:ℝ) ≤ Real.exp (-(2*r*(a-r)+(a-r)^2)/50) := by
    refine le_trans ?_ ((exp_floor (-18228288) 110096000000 (by decide +kernel)).trans
      (Real.exp_le_exp.mpr (le_trans ?_ hi))) <;> norm_num
  have hd := dens_change hp r (a-r)
  rw [show r+(a-r)=a by ring] at hd
  linarith only [hd,h0,mul_le_mul_of_nonneg_right hL h0]

theorem previous_ratio (hp : p.σ=5) (ha : a ∈ Icc (31.59:ℝ) 32.36)
    (hr : r<a) (hw : a-r ≤ 8.04) (hu : 5.8 ≤ c-a) :
    Source.mass p r a ≤ 12500*Source.mass p a c := by
  have hc : a<c := by linarith only [hu]
  have h0 : 0<r := by linarith only [ha.1,hw]
  have h1 : a ≤ 49.4 := by linarith only [ha.2]
  have he : Source.mass p r a = Q p r-Q p a := by
    rw [Source.mass,←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi hr.le) measurableSet_Ioi]
    rfl
  have hm : Q p 49.4 ≤ Q p a := measureReal_mono (Ioi_subset_Ioi h1)
  have ht : r*Source.mass p r a ≤ 25*dens p r := by
    rw [he]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _) h0.le).trans (mills hp (hr.le.trans h1))
  have hq : (25*9083)*(a+0.8) ≤ 12500*24.99*r := by linarith only [ha.1,hw]
  apply le_of_mul_le_mul_left _ h0
  linarith only [ht,previous_density hp ha.2 hr hw,query_mills hp ha.1 hu,
    mul_le_mul_of_nonneg_right hq (Source.pos p hc).le]

end Wits.Gaussian.V14.Outer.Debit.Late
end
/-! Exact transfer of branch-centered means to a common posterior query. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Central
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T f g : ℝ → ℝ} {μ z y r c a w x b d : ℝ}

def coreWeight (p : Parameters) (T : ℝ → ℝ) (μ a b z : ℝ) :=
  ∫ t in Ioc a b, pulseWeight T μ (z+0.15) t ∂p.source
def coreBias (p : Parameters) (T : ℝ → ℝ) (μ a b z : ℝ) :=
  ∫ t in Ioc a b, pulseBias T μ 0.15 (z+0.15) t ∂p.source

theorem core_nonneg (p : Parameters) (T : ℝ → ℝ) (μ a b z : ℝ) :
    0 ≤ coreWeight p T μ a b z := integral_nonneg fun _ => (Real.exp_pos _).le

theorem joint_weight (p : Parameters) (ht : Measurable T) (ha : a<b)
    (he : EqOn T f (Ioo a b)) (hd : μ-intervalMean p f a b=d) (z : ℝ) :
    coreWeight p T μ a b z =
      (lik (z+0.15) (-d)*Source.mass p a b)*den p f a b (z+0.15+d) ∧
    coreBias p T μ a b z = (lik (z+0.15) (-d)*Source.mass p a b)*
      ((0.15+d)*den p f a b (z+0.15+d)-num p f a b (z+0.15+d)) := by
  let m := intervalMean p f a b
  let v := z+0.15+d
  let w := lik (z+0.15) (-d)
  have hw (t : ℝ) : pulseWeight T μ (z+0.15) t = w * lik v (T t-m) := by
    unfold pulseWeight w v m lik
    rw [←Real.exp_add,←hd]
    congr 1
    ring
  have hx (t : ℝ) : pulseBias T μ 0.15 (z+0.15) t =
      w*((0.15+d)*lik v (T t-m)-(T t-m)*lik v (T t-m)) := by
    rw [pulseBias,weight_eq,←pulseWeight,hw]
    have hm : m=μ-d := by unfold m;linarith only [hd]
    rw [hm]
    ring
  constructor
  · unfold coreWeight
    simp_rw [hw]
    rw [integral_const_mul]
    unfold m v w
    rw [integral_lik p ha he]
    ring
  unfold coreBias
  simp_rw [hx]
  rw [integral_const_mul,integral_sub ((lik_integrable p ht m v).const_mul _).integrableOn
    (moment_integrable p ht m v).integrableOn,integral_const_mul]
  unfold m v w
  rw [integral_lik p ha he,integral_num p ha he]
  ring

theorem joint_bounded (p : Parameters) (ht : Measurable T) (ha : a<b)
    (he : EqOn T f (Ioo a b)) (hd : μ-intervalMean p f a b=d)
    (hw : |(0.15+d)*den p f a b (z+0.15+d)-num p f a b (z+0.15+d)| ≤
      w*den p f a b (z+0.15+d)) :
    |coreBias p T μ a b z| ≤ w*coreWeight p T μ a b z := by
  obtain ⟨hu,hv⟩ := joint_weight p ht ha he hd z
  have h0 : 0 ≤ lik (z+0.15) (-d)*Source.mass p a b :=
    mul_nonneg (Real.exp_pos _).le (Source.pos p ha).le
  rw [hu,hv,abs_mul,abs_of_nonneg h0,mul_left_comm w]
  exact mul_le_mul_of_nonneg_left hw h0

theorem joint_rough (p : Parameters) (ht : Measurable T) (ha : a<b) (hf : Branch f a b)
    (he : EqOn T f (Ioo a b)) (hd : μ-intervalMean p f a b ∈ Icc (0:ℝ) 8.18)
    (hw : b-a ≤ 10) (z : ℝ) :
    |coreBias p T μ a b z| ≤ 9*coreWeight p T μ a b z := by
  unfold coreBias coreWeight
  rw [←Real.norm_eq_abs,←integral_const_mul]
  apply norm_integral_le_of_norm_le ((weight_int p ht μ (z+0.15)).const_mul _).integrableOn
  filter_upwards [ae_branch p he,ae_restrict_mem measurableSet_Ioc] with t ht' ht''
  have hx := abs_le.mp (fluctuation_bound p ha hf hw (Ioc_subset_Icc_self ht''))
  unfold fluctuation at hx
  rw [Real.norm_eq_abs,pulseBias,weight_eq,pulseWeight,ht',abs_mul,
    abs_of_pos (show 0 < lik (z+0.15) (f t-μ) from Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [hx.2,hd.1],
    by linarith only [hx.1,hd.2]⟩) (Real.exp_pos _).le

theorem primary_floor (hp : p.σ=5) (ht : Measurable T) (hl : 31.59 ≤ a)
    (hc : a<c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (z : ℝ) :
    0.9994*Source.mass p a c ≤ coreWeight p T (intervalMean p f a c) a c z := by
  have hi := (joint_weight p ht hc he (sub_self _) z).1
  rw [hi,neg_zero,show lik (z+0.15) 0=1 by simp [lik],one_mul,mul_comm (Source.mass p a c)]
  refine mul_le_mul_of_nonneg_right ?_ (Source.pos p hc).le
  linarith only [den_lower p hc hf (z+0.15+0), trace_variance hp hl hc hf]

theorem primary_max (hp : p.σ=5) (ht : Measurable T) (hl : 31.59 ≤ a)
    (hc : a<c) (hf : Branch f a c) (he : EqOn T f (Ioo a c)) (hd : c-a ≤ 10)
    (hz : z ∈ Icc (-4.5:ℝ) 4.5) :
    |coreBias p T (intervalMean p f a c) a c z| ≤
      0.2*coreWeight p T (intervalMean p f a c) a c z := by
  apply joint_bounded p ht hc he (sub_self _)
  have hv : |z+0.15+0| ≤ 4.65 := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hn := abs_le.mp (pulse_num p hc hf hd hv (pulse_mid_coeff hv) (by norm_num))
  have hs := trace_variance hp hl hc hf
  have hu := den_lower p hc hf (z+0.15+0)
  exact abs_le.mpr ⟨by linarith only [hu,hs,hn.2],by linarith only [hu,hs,hn.1]⟩

theorem primary_close (hp : p.σ=5) (ht : Measurable T) (hl : 31.59 ≤ a)
    (hc : a<c) (hf : Branch f a c) (he : EqOn T f (Ioo a c)) (hd : c-a ≤ 10)
    (hz : z ∈ Icc (-1.5:ℝ) 4.5) :
    |coreBias p T (intervalMean p f a c) a c z| ≤
      0.155*coreWeight p T (intervalMean p f a c) a c z := by
  apply joint_bounded p ht hc he (sub_self _)
  have hv : |z+0.15+0| ≤ 4.65 := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hn := abs_le.mp (pulse_num p hc hf hd hv (pulse_mid_coeff hv) (by norm_num))
  have hw : |(-1.35:ℝ)| ≤ 1.35 := abs_le.mpr ⟨by norm_num,by norm_num⟩
  have hb := abs_le.mp (pulse_num p hc hf hd hw (pulse_small_coeff hw) (by norm_num))
  have hj := increasing_num p hf hc (show -1.35 ≤ z+0.15+0 by linarith only [hz.1])
  have hs := trace_variance hp hl hc hf
  have hu := den_lower p hc hf (z+0.15+0)
  exact abs_le.mpr ⟨by linarith only [hu,hs,hn.2],by linarith only [hu,hs,hb.1,hj]⟩

theorem previous_max (hp : p.σ=5) (ht : Measurable T) (hl : 23.55 ≤ r)
    (hr : r<a) (hg : Branch g r a) (he : EqOn T g (Ioo r a)) (hw : a-r ≤ 10)
    (hd : μ-intervalMean p g r a=d) (hb : d ∈ Icc (7.97:ℝ) 8.18)
    (hz : -4.5 ≤ z) :
    |coreBias p T μ r a z| ≤ 8.34*coreWeight p T μ r a z := by
  have hn : 0 ≤ coreBias p T μ r a z := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_branch p he,ae_restrict_mem measurableSet_Ioc] with t ht' ht''
    have hh := abs_le.mp (fluctuation_bound p hr hg hw (Ioc_subset_Icc_self ht''))
    unfold fluctuation at hh
    rw [pulseBias,weight_eq,ht']
    exact mul_nonneg (by linarith only [hd,hb.1,hh.2]) (Real.exp_pos _).le
  rw [abs_of_nonneg hn]
  obtain ⟨hu,hv⟩ := joint_weight p ht hr he hd z
  rw [hu,hv,mul_left_comm (8.34:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (Source.pos p hr).le)
  have hv' := pulse_var hp hl hr hg
  have hb' := (abs_le.mp (num_bound p hr hg hw)).1
  have hl' := increasing_num p hg hr (show 0 ≤ z+0.15+d by linarith only [hz,hb.1])
  have he' := den_lower p hr hg (z+0.15+d)
  have h0 : 0 ≤ den p g r a (z+0.15+d) := by linarith only [hv',he']
  linarith only [mul_le_mul_of_nonneg_right hb.2 h0,hb',hl',he',hv']

theorem previous_small (hp : p.σ=5) (ht : Measurable T) (hl : 23.55 ≤ r)
    (hr : r<a) (hg : Branch g r a) (he : EqOn T g (Ioo r a)) (hw : a-r ≤ 10)
    (hd : μ-intervalMean p g r a=d) (hb : d ∈ Icc (7.97:ℝ) 8.18)
    (hz : z ∈ Icc (-4.5:ℝ) (-1.5)) :
    coreWeight p T μ r a z ≤
      (Real.exp (7.97*(-z-0.15)-7.97^2/2)*Source.mass p r a)*1.162 := by
  have hev : lik (z+0.15) (-d) ≤ Real.exp (7.97*(-z-0.15)-7.97^2/2) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_nonneg (sub_nonneg.mpr hb.1)
      (show 0 ≤ z+0.15+(d+7.97)/2 by linarith only [hz.1,hb.1])]
  have hz' : |z+0.15+d| ≤ 6.83 := abs_le.mpr
    ⟨by linarith only [hz.1,hb.1],by linarith only [hz.2,hb.2]⟩
  have hvar := pulse_var hp hl hr hg
  have hu := pulse_den p hr hg hw hvar hz'
  rw [(joint_weight p ht hr he hd z).1]
  exact (mul_le_mul_of_nonneg_left hu (mul_nonneg (Real.exp_pos _).le
    (Source.pos p hr).le)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hev (Source.pos p hr).le) (by norm_num))

theorem previous_decrease (p : Parameters) (ht : Measurable T)
    (hr : r<a) (hg : Branch g r a) (he : EqOn T g (Ioo r a)) (hw : a-r ≤ 10)
    (hd : 7.97 ≤ μ-intervalMean p g r a) (hz : y ≤ z) :
    coreWeight p T μ r a z ≤ coreWeight p T μ r a y := by
  apply integral_mono_ae (weight_int p ht μ (z+0.15)).integrableOn
    (weight_int p ht μ (y+0.15)).integrableOn
  filter_upwards [ae_branch p he,ae_restrict_mem measurableSet_Ioc] with t ht' ht''
  have hh := abs_le.mp (fluctuation_bound p hr hg hw (Ioc_subset_Icc_self ht''))
  unfold fluctuation at hh
  rw [pulseWeight,pulseWeight,ht']
  exact Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonpos_left
    (add_le_add hz le_rfl) (by linarith only [hd,hh.2] : g t-μ ≤ 0)) _)

theorem core_split (p : Parameters) (ht : Measurable T) (hr : r<a) (ha : a<c)
    (μ z : ℝ) :
    coreWeight p T μ r c z = coreWeight p T μ r a z+coreWeight p T μ a c z ∧
    coreBias p T μ r c z = coreBias p T μ r a z+coreBias p T μ a c z := by
  have hd : Disjoint (Ioc r a) (Ioc a c) := disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
  have hu : Ioc r a ∪ Ioc a c = Ioc r c := Ioc_union_Ioc_eq_Ioc hr.le ha.le
  unfold coreWeight coreBias
  rw [←setIntegral_union hd measurableSet_Ioc (weight_int p ht μ (z+0.15)).integrableOn
    (weight_int p ht μ (z+0.15)).integrableOn,
    ←setIntegral_union hd measurableSet_Ioc (bias_int p ht μ 0.15 (z+0.15)).integrableOn
    (bias_int p ht μ 0.15 (z+0.15)).integrableOn,hu]
  exact ⟨rfl,rfl⟩

end Wits.Gaussian.V14.Outer.Debit.Late
end
/-! Posterior odds and the two central branch bounds at every noise value. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Central
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T f g : ℝ → ℝ} {μ z y r c a w x b d : ℝ}

theorem core_lift (h : y ≤ trialOdds z*x) :
    8.34*y+0.2*x ≤ trialCore z*(y+x) := by
  have hp := trialOdds_pos z
  apply le_of_mul_le_mul_right _ (show 0<1+trialOdds z by positivity)
  rw [trialCore,show (0.2+(8.34-0.2)*(trialOdds z/(1+trialOdds z)))*(y+x)*(1+trialOdds z) =
    (0.2+8.34*trialOdds z)*(y+x) by
      rw [mul_right_comm _ (y+x)]
      congr 1
      field_simp
      ring]
  linarith only [h]

theorem core_small : trialOdds (-1.5) ≤ 0.0002 := by
  have he := exp_floor 40000000 100000000000000000000000 (by decide +kernel)
  have hh : 1e8 ≤ Real.exp (-(7.97*(-(-1.5:ℝ)-0.15)-7.97^2/2)) := by
    exact (le_trans (by norm_num) he).trans (Real.exp_le_exp.mpr (by norm_num))
  unfold trialOdds
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at hh
  linarith only [hh]

structure PairData (p : Parameters) (T f g : ℝ → ℝ) (r a c : ℝ) : Prop where
  sig : p.σ=5
  mt : Measurable T
  place : a ∈ Icc (31.59:ℝ) 32.36
  len : c-a ∈ Ioc (5.8:ℝ) 8.06
  prior : r<a
  width : a-r ≤ 8.04
  first : Branch f a c
  inner : EqOn T f (Ioo a c)
  second : Branch g r a
  other : EqOn T g (Ioo r a)
  gap : intervalMean p f a c-intervalMean p g r a ∈ Icc (7.97:ℝ) 8.18

theorem PairData.next (h : PairData p T f g r a c) : a<c := by linarith only [h.len.1]
theorem PairData.low (h : PairData p T f g r a c) : 23.55 ≤ r := by linarith only [h.place.1,h.width]
theorem PairData.front (h : PairData p T f g r a c) : c-a ≤ 10 := by linarith only [h.len.2]
theorem PairData.back (h : PairData p T f g r a c) : a-r ≤ 10 := by linarith only [h.width]

theorem PairData.odds (h : PairData p T f g r a c) (hz : z ∈ Icc (-4.5:ℝ) (-1.5)) :
    coreWeight p T (intervalMean p f a c) r a z ≤
      trialOdds z*coreWeight p T (intervalMean p f a c) a c z := by
  refine (previous_small h.sig h.mt h.low h.prior h.second h.other h.back rfl h.gap hz).trans ?_
  have h₁ := previous_ratio h.sig h.place h.prior h.width h.len.1.le
  have h₂ := primary_floor h.sig h.mt h.place.1 h.next h.first h.inner z
  have h₃ : 0<Source.mass p a c := Source.pos p h.next
  have h₄ := Real.exp_pos (7.97*(-z-0.15)-7.97^2/2)
  unfold trialOdds
  linarith only [mul_le_mul_of_nonneg_left h₁ h₄.le,mul_le_mul_of_nonneg_left h₂ h₄.le,
    mul_pos h₃ h₄]

theorem PairData.control (h : PairData p T f g r a c) (z : ℝ) :
    0.9994*Source.mass p a c ≤ coreWeight p T (intervalMean p f a c) r c z ∧
    |coreBias p T (intervalMean p f a c) r c z| ≤
      trialBand z*coreWeight p T (intervalMean p f a c) r c z := by
  let μ := intervalMean p f a c
  obtain ⟨hu,hv⟩ := core_split p h.mt h.prior h.next μ z
  have h₀ := core_nonneg p T μ a c z
  have h₁ := core_nonneg p T μ r a z
  change 0.9994*Source.mass p a c ≤ coreWeight p T μ r c z ∧
    |coreBias p T μ r c z| ≤ trialBand z*coreWeight p T μ r c z
  rw [hu,hv]
  refine ⟨(primary_floor h.sig h.mt h.place.1 h.next h.first h.inner z).trans
    (le_add_of_nonneg_left h₁), (abs_add_le _ _).trans ?_⟩
  unfold trialBand
  split
  next hz =>
    have hb := previous_max h.sig h.mt h.low h.prior h.second h.other h.back
      (μ:=μ) rfl h.gap hz.1
    split
    next hl =>
      exact (add_le_add hb (primary_max h.sig h.mt h.place.1 h.next h.first h.inner
        h.front hz)).trans (core_lift (h.odds ⟨hz.1,hl⟩))
    next hl =>
      have hl' := (not_le.mp hl).le
      have h₃ := primary_close h.sig h.mt h.place.1 h.next h.first h.inner h.front
        ⟨hl',hz.2⟩
      have hv' := (previous_small h.sig h.mt h.low h.prior h.second h.other h.back
        (μ:=μ) rfl h.gap (show (-1.5:ℝ) ∈ Icc (-4.5:ℝ) (-1.5) by norm_num))
      have hm := previous_ratio h.sig h.place h.prior h.width h.len.1.le
      have hn := primary_floor h.sig h.mt h.place.1 h.next h.first h.inner z
      have he := Real.exp_pos (7.97*(-(-1.5:ℝ)-0.15)-7.97^2/2)
      have hc : coreWeight p T μ r a z ≤ trialOdds (-1.5)*coreWeight p T μ a c z := by
        refine ((previous_decrease p h.mt h.prior h.second h.other h.back
          (μ:=μ) h.gap.1 hl').trans hv').trans ?_
        unfold trialOdds μ
        linarith only [mul_le_mul_of_nonneg_left hm he.le,mul_le_mul_of_nonneg_left hn he.le,
          mul_pos (Source.pos p h.next) he]
      have hk := hc.trans (mul_le_mul_of_nonneg_right core_small h₀)
      refine (add_le_add hb h₃).trans ?_
      linarith only [hk,h₀,h₁]
  next hz =>
    have hs : μ-intervalMean p g r a ∈ Icc (0:ℝ) 8.18 :=
      ⟨(by norm_num : (0:ℝ) ≤ 7.97).trans h.gap.1,h.gap.2⟩
    have hs' : μ-intervalMean p f a c ∈ Icc (0:ℝ) 8.18 := by unfold μ;norm_num
    rw [mul_add]
    exact add_le_add (joint_rough p h.mt h.prior h.second h.other hs h.back _)
      (joint_rough p h.mt h.next h.first h.inner hs' h.front _)

end Wits.Gaussian.V14.Outer.Debit.Late
end
