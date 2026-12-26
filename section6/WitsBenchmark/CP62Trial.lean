/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP59TerminalFloor
public import WitsBenchmark.V14OuterCharge

@[expose] public section

/-! A lower bound on the value of the outgoing trace, compared with
a fixed trial at 0.15 above the preceding conditional mean. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Central Parameters Wits.Gaussian.Trace
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 1400000
set_option Elab.async false
variable {p : Parameters} {T f h : ℝ → ℝ} {a c u d v z H x : ℝ}

theorem tilt_seven (hv : |v| ≤ 0.42) :
    v*lik 7 v-v ≤ 60*v^2 := by
  rcases le_total 0 v with h|h
  · have h₀ : Real.exp (0.42*|(7:ℝ)|) ≤ 21 := by
      have hi := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
      rw [←Real.exp_nat_mul] at hi
      exact le_trans (Real.exp_le_exp.mpr (by norm_num)) (hi.trans (by norm_num))
    have hc : coeff 7 ≤ 100 := by
      rw [coeff,div_le_iff₀ (by norm_num)]
      norm_num at h₀ ⊢
      linarith only [h₀]
    have he : lik 7 v ≤ 1+v*7+100*v^2 :=
      (exponential hv 7).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))
    linarith only [mul_le_mul_of_nonneg_left he h,
      mul_le_mul_of_nonneg_right (abs_le.mp hv).2 (sq_nonneg v),sq_nonneg v]
  unfold lik
  linarith only [mul_le_mul_of_nonpos_left (Real.add_one_le_exp (v*7-v^2/2)) h,
    mul_le_mul_of_nonneg_right (abs_le.mp hv).1 (sq_nonneg v),sq_nonneg v]

theorem tilt_adv (hp : p.σ=5) (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c)
    (hw : c-a ≤ 10) (hx : x ≤ 7) : num p f a c x ≤ 0.072 := by
  let F := fluctuation p f a c
  have hi : IntegrableOn F (Ioc a c) p.source :=
    (hf.integrable p).sub (integrable_const _)
  have hq : IntegrableOn (fun t => F t^2) (Ioc a c) p.source :=
    ctr_integrable p hf (fun w => w^2) (by fun_prop)
  have hl : IntegrableOn (fun t => F t*lik 7 (F t)) (Ioc a c) p.source :=
    ctr_integrable p hf (fun w => w*lik 7 w) (by unfold lik;fun_prop)
  have hh : (∫ t in Ioc a c, F t*lik 7 (F t)-F t ∂p.source) ≤
      ∫ t in Ioc a c, 60*(F t)^2 ∂p.source := by
    apply integral_mono_ae (hl.sub hi) (hq.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact tilt_seven (fluctuation_bound p hc hf hw (Ioc_subset_Icc_self ht))
  rw [integral_sub hl hi,show (∫ t in Ioc a c, F t ∂p.source) = 0 from
    fluctuation_zero p hc hf,sub_zero,integral_const_mul] at hh
  have hm : num p f a c 7 ≤ 60*signalVar p f a c := by
    rw [num,signalVar,←mul_div_assoc]
    exact div_le_div_of_nonneg_right hh (Source.pos _ hc).le
  exact (increasing_num p hf hc hx).trans (hm.trans (by
    linarith only [trace_variance hp ha hc hf]))

theorem trial_branch (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d) (hx : d-z ≤ 7)
    (h₀ : H ≤ d-0.1) :
    (d-0.1-H)*(0.9994*Real.exp (d*z-d^2/2)*Source.mass p a c) ≤
      ∫ t in Ioc a c, term u (-z) H (T t) ∂p.source := by
  let m := intervalMean p f a c
  have e : (fun t => term u (-z) H (T t)) = (fun t =>
      Real.exp (d*z-d^2/2)*((d-H)*lik (d-z) (T t-m) -
        (T t-m)*lik (d-z) (T t-m))) := by
    funext t
    have e' : lik (-z) (T t-u) = Real.exp (d*z-d^2/2)*lik (d-z) (T t-m) := by
      unfold m lik
      rw [←Real.exp_add,←hd]
      congr 1
      ring
    rw [weight_eq,e']
    unfold m
    rw [←hd]
    ring
  rw [e,integral_const_mul,integral_sub
      (((lik_integrable p ht.adm.sig m (d-z)).const_mul _).integrableOn)
      (moment_integrable p ht.adm.sig m (d-z)).integrableOn,
    integral_const_mul,integral_lik p hc he,integral_num p hc he]
  have hD : 0.9994 ≤ den p f a c (d-z) := by
    linarith only [den_lower p hc hf (d-z),trace_variance hp ha hc hf]
  have hm : (d-0.1-H)*0.9994 ≤ (d-H)*den p f a c (d-z)-num p f a c (d-z) := by
    linarith only [mul_le_mul_of_nonneg_left hD (by linarith only [h₀] : 0 ≤ d-H),
      tilt_adv hp ha hc hf hw hx]
  linarith only [mul_le_mul_of_nonneg_left hm
    (mul_nonneg (Real.exp_pos (d*z-d^2/2)).le (Source.pos p hc).le)]

theorem trial_point (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d) (hx : d-z ≤ 7)
    (ho : Opt (p.k^2) (R h) c u) (hH : 0 ≤ H) (hzH : 1 ≤ z*H) (h₀ : H ≤ d-0.1)
    (hb : H*Q p c ≤ (d-0.1-H)*(0.9994*Real.exp (d*z-d^2/2)*Source.mass p a c)) :
    H ≤ u-h (u-z) := by
  have hi := (term_formula (μ:=p.source) ht.adm.sig u (-z) H).1
  have h₁ : 0 ≤ ∫ x in Iic a, term u (-z) H (T x) ∂p.source := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx'
    have hxv : T x ≤ intervalMean p f a c := by
      refine mean_lower hc (hf.integrable p) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_branch p he] with y hy hy'
      rw [←hy']
      exact ordered p.Kpos ((mem_Iic.mp hx').trans_lt hy.1) (ht.opt _) (ht.opt _)
    rw [term_exp]
    exact mul_nonneg (by linarith only [h₀,hxv,hd]) (Real.exp_pos _).le
  have h₂ := hb.trans (trial_branch ht hp ha hc hf he hw hd hx h₀)
  have h₃ : -H*Q p c ≤ ∫ x in Ioi c, term u (-z) H (T x) ∂p.source := by
    rw [mul_comm,Q,←smul_eq_mul,←setIntegral_const]
    apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioi
    intro x hx'
    exact trace_suffix (ordered p.Kpos (mem_Ioi.mp hx') ho (ht.opt _)) hH hzH
  rw [sub_eq_add_neg u z,le_sub_comm,←nonneg_int ht,split_int hi hc]
  linarith only [h₁,h₂,h₃]

open Gap
variable {g G b : ℕ} {B : ℝ}

theorem trial_integer (ht : Remote.Policy p T h) (hp : p.σ=5)
    (ha : 31.59 ≤ a) (hc : a < c) (hf : Branch f a c) (he : EqOn T f (Ioo a c))
    (hw : c-a ≤ 10) (hd : u-intervalMean p f a c=d) (ho : Opt (p.k^2) (R h) c u)
    (hmin : 4.6 ≤ d) (hmax : d ≤ tick G) (hu : tick G ≤ 8.8)
    (hg : 0 < tick g) (hl : tick g ≤ d-0.1)
    (hb : (b:ℝ)*tick G ≤ tick g*(0.9994*B)) (hB : B*Q p c ≤ Source.mass p a c) :
    val (Gap.total g G b) ≤ R h u := by
  letI : IsProbabilityMeasure (p.source.map T) :=
    (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hcont : Continuous h := by rw [ht.fit];exact post_cont _
  have hi : Integrable (fun z => (u-h (u+z))^2) (gaussianReal 0 1) :=
    R_integrable hcont (by linarith only [p.hs] : 0 ≤ 2*p.σ) ht.recv u
  unfold Gap.total
  refine le_trans (Gap.sum_lower hcont (v:=u) (g:=g) (G:=G) (b:=b) (n:=245) ?_) ?_
  · intro j hj hj' t htz hact
    have hlo : 1.8 ≤ tick j := by
      unfold tick
      linarith only [show (180:ℝ) ≤ j by exact_mod_cast hj]
    have hhi : tick (j+1) ≤ 4.25 := by
      unfold tick
      linarith only [show ((j+1:ℕ):ℝ) ≤ 425 by exact_mod_cast hj']
    obtain ⟨h₁,h₂⟩ := trace_bound (G:=G) (b:=b) hg htz.1
    have h₃ : Gap.likelihood (tick G) t ≤ Real.exp (d*t-d^2/2) := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_nonneg (sub_nonneg.mpr hmax)
        (by linarith only [hmin,hmax,hhi,htz.2] : 0 ≤ tick G+d-2*t)]
    have h₄ : (b:ℝ)*Gap.gain (tick G) t*Q p c ≤
        tick g*(0.9994*Real.exp (d*t-d^2/2)*Source.mass p a c) := by
      have hm : (b:ℝ)*tick G*Q p c ≤ tick g*0.9994*Source.mass p a c := by
        linarith only [mul_le_mul_of_nonneg_right hb (Q_pos p c).le,
          mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ tick g*0.9994)]
      unfold Gap.gain
      linarith only [mul_le_mul hm h₃ (Real.exp_pos _).le
        (mul_nonneg (by positivity) (Source.pos p hc).le)]
    apply trial_point ht hp ha hc hf he hw hd
      (by linarith only [hmin,hlo,htz.1,hmax,hu]) ho (val_nonneg _) hact (h₁.trans hl)
    apply le_of_mul_le_mul_left _ hg
    have hn : 0 ≤ tick g*(0.9994*Real.exp (d*t-d^2/2)*Source.mass p a c) :=
      mul_nonneg hg.le (mul_nonneg (by positivity) (Source.pos p hc).le)
    linarith only [mul_le_mul_of_nonneg_right h₂ (Q_pos p c).le,
      mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr h₁),mul_le_mul_of_nonneg_right hl hn]
  apply le_trans _ (setIntegral_le_integral hi (s:=Ioc (-tick (180+245)) (-tick 180))
    (.of_forall fun _ => sq_nonneg _))
  rw [intervalIntegral.integral_of_le (by norm_num [tick]),
    ←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  simp only [Gap.integrand,smul_eq_mul,indicator]
  split <;> simp

theorem trial_ratio (hp : p.σ=5) (ha : 31.59 ≤ a) (hc : a < c) (hhi : c ≤ 40.99)
    {k X : ℝ} (h₁ : k*(a+0.8) ≤ 0.99999*c)
    (h₂ : 1 ≤ X) (h₃ : X ≤ Real.exp ((2*a*(c-a)+(c-a)^2)/50))
    (h₄ : B ≤ k*(X-1)) :
    B*Q p c ≤ Source.mass p a c := by
  have ha' : 0 < a := by linarith only [ha]
  have hmid : 25*(dens p a-dens p c) ≤ (a+0.8)*Source.mass p a c := by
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
    unfold Source.mass
    linarith only [he,mul_le_mul_of_nonneg_left hv (measureReal_nonneg (μ:=p.source)
      (s:=Ioc a c))]
  have htail : 0.99999*c*Q p c ≤ 25*dens p c := by
    have hT := (div_lt_iff₀ (Q_pos _ _)).mp (Q_small hp)
    have hq : Q p 40.99 ≤ Q p c := measureReal_mono (Ioi_subset_Ioi hhi)
    have hh : 0.99999*Q p c ≤ Q p c-Q p 49.4 := by linarith only [hT,hq]
    linarith only [mul_le_mul_of_nonneg_left hh (ha'.le.trans hc.le),
      Debit.mills hp (by linarith only [hhi] : c ≤ 49.4)]
  have he : X*dens p c ≤ dens p a := by
    have hd := dens_change hp a (c-a)
    rw [show a+(c-a)=c by ring,neg_div,Real.exp_neg] at hd
    refine (mul_le_mul_of_nonneg_right h₃ (show 0 ≤ dens p c from gaussianPDFReal_nonneg ..)).trans_eq ?_
    rw [hd,←mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne',one_mul]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < a+0.8)
  have hQ := (Q_pos p c).le
  have hX := sub_nonneg.mpr h₂
  linarith only [mul_le_mul_of_nonneg_right h₄
      (mul_nonneg (by positivity : 0 ≤ a+0.8) hQ),
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg hX hQ),
    mul_le_mul_of_nonneg_left htail hX,he,hmid]

/-- The trial value enters only through comparison at one action. -/
structure TrialData (p : Parameters) (T f h : ℝ → ℝ) (a c u d : ℝ) : Prop where
  policy : Remote.Policy p T h
  sigma : p.σ=5
  cost : p.k^2=0.04
  loc : a ∈ Icc (31.59:ℝ) 32.36
  length : c-a ∈ Ioc (5.8:ℝ) 8.06
  branch : Branch f a c
  same : EqOn T f (Ioo a c)
  mean : 3.819 ≤ intervalMean p f a c - a
  offset : u-intervalMean p f a c=d
  jump : 4.6 ≤ d
  trace : Opt (p.k^2) (R h) c u
  risk : R h u < 0.22


def balance (d H : ℝ) := 0.04*(d-0.15)*(d+0.15-2*H)

theorem TrialData.debit (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    {l H : ℝ} (h₁ : l ≤ d) (h₂ : 4.6 ≤ l) (h₃ : c-a-3.819 ≤ H)
    (h₄ : H ≤ 4.241) : R h u + balance l H ≤ 0.13 := by
  let m := intervalMean p f a c
  have hm : c-m ≤ H := by unfold m;linarith only [w.mean,h₃]
  have hopt := w.trace (m+0.15)
  rw [row,row,w.cost] at hopt
  have hv : u-m = d := w.offset
  have hr : R h (m+0.15) ≤ 0.13 := ht
  rw [←hv] at h₁
  unfold balance
  linarith only [hopt,hr,mul_nonneg (by linarith only [h₁,h₂] : 0 ≤ u-m-0.15)
    (sub_nonneg.mpr hm),mul_nonneg (sub_nonneg.mpr h₁)
      (by linarith only [h₁,h₂,h₄] : 0 ≤ l+(u-m)-2*H)]

theorem TrialData.reject (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    {l H : ℝ} (h₁ : l ≤ d) (h₂ : 4.6 ≤ l) (h₃ : c-a-3.819 ≤ H)
    (h₄ : H ≤ 4.241) (h₅ : 0.13 < balance l H) : False := by
  have hr : 0 ≤ R h u := integral_nonneg fun _ => sq_nonneg _
  linarith only [w.debit ht h₁ h₂ h₃ h₄,h₅,hr]

theorem TrialData.above (w : TrialData p T f h a c u d)
    (hB : B*Q p c ≤ Source.mass p a c)
    (g G b M : ℕ) (hm : M ≤ Gap.total g G b)
    (hargs : 0 < tick g ∧ tick g ≤ d-0.1 ∧ tick G ≤ 8.8 ∧
      (b:ℝ)*tick G ≤ tick g*(0.9994*B))
    (hm' : 0.22 ≤ val M) : tick G ≤ d := by
  by_contra! hh
  have hpos : a < c := by linarith only [w.length.1]
  have hr := trial_integer w.policy w.sigma w.loc.1 hpos w.branch w.same
    (by linarith only [w.length.2]) w.offset w.trace w.jump hh.le
    hargs.2.2.1 hargs.1 hargs.2.1 hargs.2.2.2 hB
  have hprice : val M ≤ R h u :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) unit_pos.le).trans hr
  exact (not_le_of_gt w.risk) (hm'.trans hprice)

theorem TrialData.advance (w : TrialData p T f h a c u d)
    (ht : R h (intervalMean p f a c+0.15) ≤ 0.13)
    {l H : ℝ} (hB : B*Q p c ≤ Source.mass p a c)
    (h₁ : l ≤ d) (h₂ : 4.6 ≤ l) (h₃ : c-a-3.819 ≤ H) (h₄ : H ≤ 4.241)
    (g G b M : ℕ) (hm : M ≤ Gap.total g G b)
    (hargs : 0 < tick g ∧ tick g ≤ l-0.1 ∧ tick G ≤ 8.8 ∧
      (b:ℝ)*tick G ≤ tick g*(0.9994*B))
    (hm' : 0.22 ≤ val M ∨ 0.13 < val M + balance l H) :
    tick G ≤ d := by
  by_contra! hh
  have hpos : a < c := by linarith only [w.length.1]
  have hr := trial_integer w.policy w.sigma w.loc.1 hpos w.branch w.same
    (by linarith only [w.length.2]) w.offset w.trace w.jump hh.le
    hargs.2.2.1 hargs.1 (hargs.2.1.trans (sub_le_sub_right h₁ _)) hargs.2.2.2 hB
  have hprice : val M ≤ R h u :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) unit_pos.le).trans hr
  rcases hm' with h'|h'
  · exact (not_le_of_gt w.risk) (h'.trans hprice)
  exact (not_le_of_gt h') ((add_le_add hprice le_rfl).trans (w.debit ht h₁ h₂ h₃ h₄))


/-- A fourth moment times the shifted likelihood decays beyond its
stationary point. Both discarded pieces of the comparison use this. -/
theorem tilt_four {r k L M Y : ℝ} (hl : L ≤ x) (hr : r ≤ L)
    (hm : 4 ≤ k*(L-r)) (hv : (L-r)^4 ≤ Y*Real.exp (k*L-M)) :
    (x-r)^4*Real.exp (M-k*x) ≤ Y := by
  have he : x-r ≤ (L-r)*Real.exp (k*(x-L)/4) := by
    linarith only [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k*(x-L)/4)) (sub_nonneg.mpr hr)]
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr (hr.trans hl)) he 4
  rw [mul_pow,←Real.exp_nat_mul] at hh
  apply le_trans (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  rw [mul_assoc,←Real.exp_add,show (↑(4:ℕ):ℝ)*(k*(x-L)/4)+(M-k*x) = -(k*L-M) by push_cast;ring,
    Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact hv

theorem trial_C {w : ℝ} (hw : w ≤ -14.70) :
    (w-0.15)^4*Real.exp ((-7)^2-(-7-0.15)*w) ≤ 1e-19 := by
  have he := exp_floor 112210000 1000000000000000000000000000000000000000 (by decide +kernel)
  norm_num at he
  rw [show (w-0.15)^4 = (-w- -0.15)^4 by ring,
    show (-7)^2-(-7-0.15)*w = 49-7.15*(-w) by ring]
  refine tilt_four (L:=14.70) (by linarith only [hw]) (by norm_num) (by norm_num) ?_
  norm_num
  linarith only [he]

theorem trial_D {w : ℝ} (hw : 6.9 ≤ w) :
    (w-0.15)^4*Real.exp (3.45^2-(3.45-0.15)*w) ≤ 0.04 := by
  have he := exp_floor 21735000 52000000000000000000 (by decide +kernel)
  norm_num at he
  refine tilt_four hw (by norm_num) (by norm_num) ?_
  norm_num
  linarith only [he]

end Wits.Gaussian.V14.Outer.Debit.Late

end
