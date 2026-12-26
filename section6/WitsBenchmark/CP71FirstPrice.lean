/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP70FirstCap

@[expose] public section

-- V14RankMirrorPrice.lean
section
/-! Summing the paired prices, including the original unbounded noise
integrals. The calculation is applied to the tested signal itself. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Initial
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Adjacent Transfer Central
open V11.Swap V11.RMS
set_option maxRecDepth 50000
set_option maxHeartbeats 10500000
set_option Elab.async false
set_option autoImplicit false
variable {f h : ℝ → ℝ} {a b x y z B L M U : ℝ}
variable {m n : ℤ} {s : ℕ → Offer}

def line (f : ℝ → ℝ) (z : ℝ) := charge f z*gaussianPDFReal 0 1 z

theorem line_cont (hc : Continuous f) : Continuous (line f) := by
  unfold line charge crossing gaussianPDFReal
  fun_prop

theorem cost_sum (hp : Paired f (T m) (T n)) (hc : Continuous f)
    (hs : ∀ i : Fin 320, Offered m n (knot i.val) (knot (i.val+1)) (s i.val))
    (j : ℕ) (hj : j ≤ 320) :
    (∫ z in T (knot 0)..T (knot j), line f z) ≤
       ((∑ i ∈ Finset.range j, (s i).price : ℤ):ℝ)/10^12 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hw : T (knot (j+1))-T (knot j) = 1/40 := by unfold knot T;push_cast;ring
    have hv : 0 ≤ T (knot j) := by unfold T knot;push_cast;positivity
    rw [Finset.sum_range_succ,←intervalIntegral.integral_add_adjacent_intervals
      ((line_cont hc).intervalIntegrable _ (T (knot j))) ((line_cont hc).intervalIntegrable _ _),
      Int.cast_add,add_div]
    refine add_le_add (ih (by omega)) ?_
    refine le_trans (b:=∫ _ in T (knot j)..T (knot (j+1)), 40*((s j).price:ℝ)/10^12)
      (intervalIntegral.integral_mono_on (by linarith only [hw])
        ((line_cont hc).intervalIntegrable _ _) intervalIntegrable_const
        (fun _ hz => charge_cell hp (hs ⟨j,hj⟩) hz hv)) ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,hw]
    exact le_of_eq (by ring)

theorem cost_total (hp : Paired f (T m) (T n)) (hc : Continuous f)
    (hs : ∀ i : Fin 320, Offered m n (knot i.val) (knot (i.val+1)) (s i.val)) :
    (∫ z in Icc (2:ℝ) 10, charge f z ∂noise) ≤
       ((∑ i ∈ Finset.range 320, (s i).price : ℤ):ℝ)/10^12 := by
  refine le_trans (le_of_eq ?_) (cost_sum hp hc hs 320 le_rfl)
  rw [show T (knot 0) = 2 by norm_num [T,knot],show T (knot 320) = 10 by norm_num [T,knot],
    intervalIntegral.integral_of_le (by norm_num),Measure.restrict_congr_set (μ:=volume) Ioc_ae_eq_Icc,
    ←integral_indicator measurableSet_Icc,←integral_indicator measurableSet_Icc,
    noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply integral_congr_ae
  filter_upwards with z
  simp only [indicator,smul_eq_mul,line]
  split <;> ring

theorem abs_midpoint (hc : Continuous f) (hm : Monotone f)
    (hi : Integrable (fun x => (f x)^2) noise) (hr : (∫ x, (f x)^2 ∂noise) ≤ 0.19) :
    |f 0| ≤ 1 := by
  obtain ⟨hi',he⟩ := duo_int ((hc.pow 2).measurable) hi
  have hh (x : ℝ) : (f 0)^2 ≤ (f x)^2+(f (-x))^2 := by
    rcases le_total 0 (f 0) with hv|hv
    · rcases le_total 0 x with h|h
      · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hv (hm h) 2) (sq_nonneg _)
      exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ hv (hm (neg_nonneg.mpr h)) 2)
    have hq (t : ℝ) (ht : t ≤ 0) : (f 0)^2 ≤ (f t)^2 := by
      have h := pow_le_pow_left₀ (neg_nonneg.mpr hv) (neg_le_neg (hm ht)) 2
      rwa [neg_sq,neg_sq] at h
    rcases le_total 0 x with h|h
    · exact le_add_of_nonneg_of_le (sq_nonneg _) (hq _ (neg_nonpos.mpr h))
    exact le_add_of_le_of_nonneg (hq _ h) (sq_nonneg _)
  have hv : (f 0)^2 ≤ 2*(∫ x, (f x)^2 ∂noise) :=
    (avg_const ((f 0)^2)).mono ⟨hi',he⟩ hh
  apply abs_le.mpr
  constructor <;> nlinarith only [hr,hv,sq_nonneg (f 0-1),sq_nonneg (f 0+1)]

theorem tall_cap (hm : M ≤ 30) (hz : 0 ≤ z) :
    Cap M z (2*z+14) (2*z+14) := by
  have h₁ : 0 ≤ (2*z+14)^2/2-(2*z+14)*z-0.35*z-0.35^2/2 := by linarith only [hz]
  refine ⟨by linarith only [hz],by linarith only [hz],by ring_nf;norm_num,?_⟩
  refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg (show 0 ≤ 2*z+14-z by linarith only [hz]) (show 0 ≤ 2*z+14-0.35 by linarith only [hz]))
    (Real.one_le_exp h₁))
  nlinarith only [hz,hm,sq_nonneg z]

theorem Paired.linearity (hp : Paired f L M) (hl : L ≤ 30) (hr : M ≤ 30) (z : ℝ) :
    |f z| ≤ 2*|z|+14 := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hp.zero).1,hp.order h,h],
      hp.right ⟨h,le_rfl⟩ (tall_cap hr h)⟩
  have ht := neg_nonneg.mpr h
  have hy : -f (- -z) ≤ 2*(-z)+14 := hp.left ⟨ht,le_rfl⟩ (tall_cap hl ht)
  rw [neg_neg] at hy
  rw [abs_of_nonpos h]
  exact abs_le.mpr ⟨by linarith only [hy],
    by linarith only [(abs_le.mp hp.zero).2,hp.order h,h]⟩

theorem even_charge (f : ℝ → ℝ) (z : ℝ) : charge f (-z) = charge f z := by
  unfold charge crossing
  rw [neg_neg]
  ring

theorem compact_pair (hf : Monotone f) (z : ℝ) :
    duo ((Icc (-10:ℝ) 10).indicator (fun z => crossing z (f z))) z ≤
    duo ((Icc (2:ℝ) 10).indicator (charge f)) z := by
  suffices H : ∀ x ≥ (0:ℝ), duo ((Icc (-10:ℝ) 10).indicator (fun z => crossing z (f z))) x ≤
      duo ((Icc (2:ℝ) 10).indicator (charge f)) x by
    rcases le_total 0 z with h|h
    · exact H z h
    simpa only [duo,neg_neg,add_comm] using H (-z) (neg_nonneg.mpr h)
  intro x hx
  rw [duo,duo,indicator_of_notMem (show -x ∉ Icc (2:ℝ) 10 from
    fun h => by linarith only [hx,h.1]),add_zero]
  rcases le_or_gt x 10 with h|h
  · rw [indicator_of_mem (show x ∈ Icc (-10:ℝ) 10 from ⟨by linarith only [hx],h⟩),
      indicator_of_mem (show -x ∈ Icc (-10:ℝ) 10 from
        ⟨by linarith only [h],by linarith only [hx]⟩)]
    rcases le_or_gt 2 x with hh|hh
    · rw [indicator_of_mem (show x ∈ Icc (2:ℝ) 10 from ⟨hh,h⟩)]
      exact le_of_eq (by unfold charge crossing;ring)
    rw [indicator_of_notMem (show x ∉ Icc (2:ℝ) 10 from fun e => not_lt_of_ge e.1 hh)]
    have h₀ : x^2-5.4 ≤ 0 := by linarith only [pow_le_pow_left₀ hx hh.le 2]
    unfold crossing
    linarith only [mul_nonpos_of_nonpos_of_nonneg h₀ (sq_nonneg (f x)),
      mul_nonpos_of_nonpos_of_nonneg h₀ (sq_nonneg (f (-x))),
      mul_le_mul_of_nonneg_left (hf ((neg_nonpos.mpr hx).trans hx)) hx]
  rw [indicator_of_notMem (show x ∉ Icc (-10:ℝ) 10 from fun e => not_lt_of_ge e.2 h),
    indicator_of_notMem (show -x ∉ Icc (-10:ℝ) 10 from fun e => by linarith only [e.1,h]),
    indicator_of_notMem (show x ∉ Icc (2:ℝ) 10 from fun e => not_lt_of_ge e.2 h),add_zero]

theorem compact_price (hc : Continuous f) (hf : Monotone f) :
    (∫ z in Icc (-10:ℝ) 10, crossing z (f z) ∂noise) ≤
    (∫ z in Icc (2:ℝ) 10, charge f z ∂noise) := by
  have h₁ : Continuous (fun z => crossing z (f z)) := by unfold crossing;fun_prop
  have h₂ : Continuous (charge f) := by unfold charge crossing;fun_prop
  have h₃ := duo_int (h₁.measurable.indicator measurableSet_Icc)
    (integrable_indicator_iff measurableSet_Icc |>.mpr
      (h₁.integrableOn_Icc (a:= -10) (b:=10) (μ:=noise)))
  have h₄ := duo_int (h₂.measurable.indicator measurableSet_Icc)
    (integrable_indicator_iff measurableSet_Icc |>.mpr
      (h₂.integrableOn_Icc (a:=2) (b:=10) (μ:=noise)))
  have h₅ := integral_mono h₃.1 h₄.1 (compact_pair hf)
  rw [h₃.2,h₄.2,integral_indicator measurableSet_Icc,integral_indicator measurableSet_Icc] at h₅
  linarith only [h₅]

def relativeFit (h : ℝ → ℝ) (x z : ℝ) := h (x+z)-x

theorem relative_price (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ z, |h z| ≤ 2*|z|+B) (x : ℝ) :
    Avg (fun z => crossing z (relativeFit h x z))
      (deriv (deriv (R h)) x/2-1-2.2*R h x) := by
  have hi : Avg (fun z => (x-h (x+z))^2) (R h x) := ⟨R_integrable hc hb hg x,rfl⟩
  refine ((((avg_second hc hb hg x).scale (1/2)).minus (avg_const 1)).minus
    (hi.scale 2.2)).congr (fun _ => ?_) (by ring)
  unfold crossing relativeFit Central.second
  ring

theorem initial_price (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ z, |h z| ≤ 2*|z|+B)
    (hp : Paired (relativeFit h x) L M) (hl : L ≤ 30) (hr : M ≤ 30) :
    deriv (deriv (R h)) x/2-1-2.2*R h x <
      (∫ z in Icc (2:ℝ) 10, charge (relativeFit h x) z ∂noise)+10^(-9:ℤ) := by
  let g := relativeFit h x
  let F := fun z => crossing z (g z)
  have h₀ : Continuous g := by unfold g relativeFit;fun_prop
  have hi := relative_price hc hb hg x
  have hq (z : ℝ) : F z = Adjacent.diff 0 0 2.2 z 0 (g z) := by
    unfold F crossing Adjacent.diff Adjacent.weight Adjacent.cross likelihood
    simp only [zero_mul,zero_div,zero_pow (by decide : 2 ≠ 0),sub_zero,Real.exp_zero]
    ring
  have ho := OneSided.Fees.outside_bound hi.1 (by norm_num : |(0:ℝ)| ≤ 0.5) (fun z => by
    change |F z| ≤ _
    rw [hq]
    exact diff_abs (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2.2)];norm_num) (by norm_num) (hp.linearity hl hr z))
  have hd : outside 10 = (Icc (-10:ℝ) 10)ᶜ := by
    ext z
    simp only [outside,mem_setOf_eq,mem_compl_iff,mem_Icc,←abs_le,not_le]
  rw [hd] at ho
  rw [←hi.2,←integral_add_compl (s:=Icc (-10) 10) measurableSet_Icc hi.1]
  exact add_lt_add_of_le_of_lt (compact_price h₀ hp.order) ho

end Wits.Gaussian.V14.Inward.Reach.Joint.Initial

end
end
-- V14RankMirrorTrace.lean
section
/-! The actual Gaussian posterior obeys both wing bounds. The likelihood
is compared before normalization, allowing zero mass on either wing. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Initial
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Adjacent
set_option maxRecDepth 50000
set_option maxHeartbeats 11000000
set_option Elab.async false
set_option autoImplicit false
variable {S : ℝ → ℝ} {x y z B C L M r q c e : ℝ} {I E : Set ℝ}

theorem posterior_coefficient (hs : S ∈ classical.canonical)
    (y x e c : ℝ) :
    let μ := classical.source.map S
    let f := fun t => (e*(S t-x)-c)*W y (S t)
    Integrable f classical.source ∧
    (∫ t, f t ∂classical.source) = (e*(classical.fit S y-x)-c)*Z μ y := by
  let μ := classical.source.map S
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hs.1.sig.aemeasurable).mpr inferInstance
  have h₁ : Integrable (fun t => S t * W y (S t)) classical.source := (Mint μ y).comp_measurable hs.1.sig
  have h₂ : Integrable (fun t => W y (S t)) classical.source := (Zint μ y).comp_measurable hs.1.sig
  have h₃ : ∀ t, (e*(S t-x)-c)*W y (S t) =
      e*(S t*W y (S t))-(e*x+c)*W y (S t) := by intro t;ring
  dsimp only
  simp_rw [h₃]
  refine ⟨(h₁.const_mul e).sub (h₂.const_mul _),?_⟩
  rw [integral_sub (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul]
  have h₄ : Wits.Gaussian.M μ y = ∫ t, S t*W y (S t) ∂classical.source :=
    integral_map hs.1.sig.aemeasurable (Mint μ y).aestronglyMeasurable
  have h₅ : Z μ y = ∫ t, W y (S t) ∂classical.source :=
    integral_map hs.1.sig.aemeasurable (Zint μ y).aestronglyMeasurable
  rw [←h₄,←h₅]
  change _ = (e*(Wits.Gaussian.M μ y/Z μ y-x)-c)*Z μ y
  have hz := (Zpos μ y).ne'
  field_simp
  ring

theorem actual_cap (hs : S ∈ classical.canonical)
    (hi : MeasurableSet I) (he : MeasurableSet E) (hd : Disjoint I E)
    (h₁ : ∀ᵐ t ∂classical.source, t ∈ I → |S t-x| ≤ 0.35)
    (h₂ : ∀ᵐ t ∂classical.source, t ∉ I → t ∉ E → e*(S t-x) ≤ 0)
    (hu : |e| = 1) (hm : 0 < M) (hM : classical.source.real E ≤ M*classical.source.real I)
    (hz : z ∈ Icc 0 r) (hp : Cap M r q c) :
    e*(classical.fit S (x+e*z)-x) ≤ c := by
  let y := x+e*z
  let D := (c-0.35)*Real.exp (-0.35*r-0.35^2/2)*W y x
  let μ := classical.source.map S
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hs.1.sig.aemeasurable).mpr inferInstance
  let f := fun t => (e*(S t-x)-c)*W y (S t)
  have hf (t : ℝ) : W y (S t) = Real.exp ((e*(S t-x))*z-(e*(S t-x))^2/2)*W y x := by
    have hh : e^2 = 1 := by rw [←sq_abs,hu,one_pow]
    unfold W y
    rw [← Real.exp_add,mul_pow e,hh]
    congr 1
    ring
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (by linarith only [hp.1]) (Real.exp_pos _).le)
    (Wpos _ _).le
  obtain ⟨hi₀,he₀⟩ := posterior_coefficient hs y x e c
  have hu₀ := (integrable_const (μ:=classical.source) D).indicator he
  have hv₀ := (integrable_const (μ:=classical.source) (M*D)).indicator hi
  have ha : ∀ᵐ t ∂classical.source, M*f t ≤
      E.indicator (fun _ => D) t-I.indicator (fun _ => M*D) t := by
    filter_upwards [h₁,h₂] with t ht hv
    by_cases hb : t ∈ I
    · rw [indicator_of_notMem (disjoint_left.mp hd hb),indicator_of_mem hb,zero_sub,←mul_neg]
      apply mul_le_mul_of_nonneg_left _ hm.le
      have hw : |e*(S t-x)| ≤ 0.35 := by rw [abs_mul,hu,one_mul];exact ht hb
      have hh := mul_le_mul_of_nonneg_right (constant_floor hz hp.1 hw) (Wpos y x).le
      unfold f D
      rw [hf]
      linarith only [hh]
    rw [indicator_of_notMem hb,sub_zero]
    by_cases hk : t ∈ E
    · rw [indicator_of_mem hk]
      unfold f D
      rw [hf,←mul_assoc,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Wpos _ _).le
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hm.le)
        (Real.exp_pos _).le).trans (hp.lower_bound hz hm.le (e*(S t-x)))
    rw [indicator_of_notMem hk]
    exact mul_nonpos_of_nonneg_of_nonpos hm.le (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hv hb hk,hp.1]) (Wpos _ _).le)
  have hb := integral_mono_ae (hi₀.const_mul M) (hu₀.sub hv₀) ha
  simp only [Pi.sub_apply] at hb
  rw [integral_const_mul,he₀,integral_sub hu₀ hv₀,integral_indicator he,integral_indicator hi,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hb
  have hw := mul_le_mul_of_nonneg_right hM hD
  have hh : (e*(classical.fit S y-x)-c)*Z μ y ≤ 0 := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hb,hw]
  exact sub_nonpos.mp (le_of_mul_le_mul_right (by rw [zero_mul];exact hh) (Zpos μ y))

theorem actual_paired (hs : S ∈ classical.canonical)
    (hi : MeasurableSet I) (h₁ : ∀ᵐ t ∂classical.source, t ∈ I → |S t-x| ≤ 0.35)
    (hl : 0 < L) (hL : classical.source.real Iᶜ ≤ L*classical.source.real I)
    (hr : 0 < M) (hM : classical.source.real E ≤ M*classical.source.real I)
    (he : MeasurableSet E) (hd : Disjoint I E)
    (h₂ : ∀ᵐ t ∂classical.source, t ∉ I → t ∉ E → S t ≤ x)
    (hv : R (classical.fit S) x ≤ 0.19) :
    Paired (relativeFit (classical.fit S) x) L M := by
  let μ := classical.source.map S
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hs.1.sig.aemeasurable).mpr inferInstance
  have hi' := (signal_moment classical.source_moment.1 hs.1).2.1
  have hf : Continuous (classical.fit S) := post_cont μ
  have hg := post_growth hi'
  have ho : Monotone (relativeFit (classical.fit S) x) := by
    intro u v h
    exact sub_le_sub ((post_mono μ) (add_le_add le_rfl h)) le_rfl
  have hc : Continuous (relativeFit (classical.fit S) x) := by unfold relativeFit;fun_prop
  have hq : Avg (fun z => relativeFit (classical.fit S) x z ^2) (R (classical.fit S) x) := by
    have hw : Avg (fun z => (x-classical.fit S (x+z))^2) (R (classical.fit S) x) :=
      ⟨R_integrable hf (Real.sqrt_nonneg _) hg x,rfl⟩
    exact hw.congr (fun z => by unfold relativeFit;ring) rfl
  refine ⟨ho,abs_midpoint hc ho hq.1 (hq.2.trans_le hv),?_,?_⟩
  · intro z r q c hz hp
    have hh := actual_cap hs hi hi.compl disjoint_compl_right h₁
      (e:= -1) (by filter_upwards with t ht ht';exact (ht' ht).elim)
      (by norm_num) hl hL hz hp
    simpa only [relativeFit,neg_one_mul] using hh
  intro z r q c hz hp
  have hh := actual_cap hs hi he hd h₁ (e:=1) (by
    filter_upwards [h₂] with t ht h h'
    rw [one_mul]
    exact sub_nonpos.mpr (ht h h')) (by norm_num) hr hM hz hp
  simpa only [relativeFit,one_mul] using hh

theorem central_bound (hs : S ∈ classical.canonical)
    (hv : R (classical.fit S) x ≤ 0.19)
    (hp : Paired (relativeFit (classical.fit S) x) (T 2600) (T 2600)) :
    deriv (deriv (R (classical.fit S))) x/2 ≤ 1.667 := by
  let μ := classical.source.map S
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hs.1.sig.aemeasurable).mpr inferInstance
  have hi' := (signal_moment classical.source_moment.1 hs.1).2.1
  have hf : Continuous (classical.fit S) := post_cont μ
  have hc : Continuous (relativeFit (classical.fit S) x) := by unfold relativeFit;fun_prop
  have hu := initial_price hf (Real.sqrt_nonneg _) (post_growth hi') hp
    (by norm_num [T]) (by norm_num [T])
  have hw := cost_total hp hc centerGrid_valid
  have hd : ((∑ i ∈ Finset.range 320, (centerGrid i).price : ℤ):ℝ) ≤ 240000000000 := by
    exact_mod_cast centerGrid_sum
  norm_num at hu
  linarith only [hu,hw,hd,hv]

theorem first_bound (hs : S ∈ classical.canonical)
    (hv : R (classical.fit S) x ≤ 0.19)
    (hp : Paired (relativeFit (classical.fit S) x) (T 30000) (T 405)) :
    deriv (deriv (R (classical.fit S))) x/2 ≤ 1.703 := by
  let μ := classical.source.map S
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hs.1.sig.aemeasurable).mpr inferInstance
  have hi' := (signal_moment classical.source_moment.1 hs.1).2.1
  have hf : Continuous (classical.fit S) := post_cont μ
  have hc : Continuous (relativeFit (classical.fit S) x) := by unfold relativeFit;fun_prop
  have hu := initial_price hf (Real.sqrt_nonneg _) (post_growth hi') hp
    (by norm_num [T]) (by norm_num [T])
  have hw := cost_total hp hc firstGrid_valid
  have hd : ((∑ i ∈ Finset.range 320, (firstGrid i).price : ℤ):ℝ) ≤ 260000000000 := by
    exact_mod_cast firstGrid_sum
  norm_num at hu
  linarith only [hu,hw,hd,hv]

end Wits.Gaussian.V14.Inward.Reach.Joint.Initial

end
end
