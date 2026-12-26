/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP58WideCosts_T
public import WitsBenchmark.V14OuterE22Receiver
public import WitsBenchmark.V14OuterExcess
public import WitsBenchmark.V14OuterArcRates

@[expose] public section

-- V14OuterE22ZBudget
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Rows Parameters
variable {p : Parameters} {x u : ℝ}

theorem density (hp : p.σ = 5) (x : ℝ) (he : u ≤ Real.exp (x^2/50)) (hu : 0 < u) :
    Central.dens p x ≤ 0.39895/5/u := by
  rw [dens_eq hp,neg_div,Real.exp_neg,←div_eq_mul_inv]
  exact div_le_div₀ (by norm_num) (div_le_div_of_nonneg_right Gap.Lift.normal_high.le
    (by norm_num)) hu he
end Debit.Fill

namespace Debit.Fill
open Rows Parameters
variable {p : Parameters}

theorem n202 : TableBound.Q 2.02 ≤ 0.025675564003 := by
  have hh := exp_floor 4080400 7692146411072175 (by decide +kernel)
  rw [show ((4080400:ℤ):ℝ)/2000000 = 2.02^2/2 by norm_num] at hh
  push_cast at hh
  linarith only [gaussian 2.02 hh (by norm_num)]

theorem n230 : TableBound.Q 2.3 ≤ 0.012316356803 := by
  have hh := exp_floor 5290000 14083441878412572 (by decide +kernel)
  rw [show ((5290000:ℤ):ℝ)/2000000 = 2.3^2/2 by norm_num] at hh
  push_cast at hh
  linarith only [gaussian 2.3 hh (by norm_num)]

theorem n478 : TableBound.Q 4.78 ≤ 9.1206478315e-7 := by
  have hh := exp_floor 22848400 91509318307567779860 (by decide +kernel)
  rw [show ((22848400:ℤ):ℝ)/2000000 = 4.78^2/2 by norm_num] at hh
  push_cast at hh
  linarith only [gaussian 4.78 hh (by norm_num)]

theorem n680 : TableBound.Q 6.8 ≤ 5.3398430341e-12 := by
  have hh := exp_floor 46240000 10987060095583491494788544 (by decide +kernel)
  rw [show ((46240000:ℤ):ℝ)/2000000 = 6.8^2/2 by norm_num] at hh
  push_cast at hh
  linarith only [gaussian 6.8 hh (by norm_num)]

theorem n770 : TableBound.Q 7.7 ≤ 6.9148003189e-15 := by
  have hh := exp_floor 59290000 7492875822018778290261216387 (by decide +kernel)
  rw [show ((59290000:ℤ):ℝ)/2000000 = 7.7^2/2 by norm_num] at hh
  push_cast at hh
  linarith only [gaussian 7.7 hh (by norm_num)]

theorem n1048 : TableBound.Q 10.48 ≤ 5.3855285274e-26 := by
  have hh := exp_floor 109830400 706853300762768229845670648857824975806 (by decide +kernel)
  rw [show ((109830400:ℤ):ℝ)/2000000 = 10.48^2/2 by norm_num] at hh
  push_cast at hh
  linarith only [gaussian 10.48 hh (by norm_num)]

theorem d3146 (hp : p.σ = 5) : Central.dens p 31.46 ≤ 2.0195496277e-10 := by
  have hh := exp_floor 39589264 395088482586351610925411 (by decide +kernel)
  rw [show ((39589264:ℤ):ℝ)/2000000 = 31.46^2/50 by norm_num] at hh
  push_cast at hh
  linarith only [density hp 31.46 hh (by norm_num)]

end Debit.Fill

namespace Debit.Fill
open Rows Parameters
variable {p : Parameters}

theorem q23650 (hp : p.σ = 5) : Q p 23.65 ≤ 1.1226332569e-6 := by
  have hv := (area_bound (x:=23650) (a:=6266556616883204795828926) (b:=6266556616883204795828931) (by decide +kernel)).1
  rw [show coord 23650 = 23.65 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

theorem q27550 (hp : p.σ = 5) : Q p 27.55 ≤ 1.7942229475e-8 := by
  have hv := (area_bound (x:=27550) (a:=6266570461711827482462095) (b:=6266570461711827482462100) (by decide +kernel)).1
  rw [show coord 27550 = 27.55 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

theorem q31220 (hp : p.σ = 5) : Q p 31.22 ≤ 2.1326646779e-10 := by
  have hv := (area_bound (x:=31220) (a:=6266570683904683586332284) (b:=6266570683904683586332289) (by decide +kernel)).1
  rw [show coord 31220 = 31.22 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

theorem q31370 (hp : p.σ = 5) : Q p 31.37 ≤ 1.7594959321e-10 := by
  have hv := (area_bound (x:=31370) (a:=6266570684372367056697201) (b:=6266570684372367056697206) (by decide +kernel)).1
  rw [show coord 31370 = 31.37 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

theorem q31460 (hp : p.σ = 5) : Q p 31.46 ≤ 1.567054979e-10 := by
  have hv := (area_bound (x:=31460) (a:=6266570684613548703800885) (b:=6266570684613548703800890) (by decide +kernel)).1
  rw [show coord 31460 = 31.46 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

theorem q31890 (hp : p.σ = 5) : Q p 31.89 ≤ 8.9710479745e-11 := by
  have hv := (area_bound (x:=31890) (a:=6266570685453181254399134) (b:=6266570685453181254399139) (by decide +kernel)).1
  rw [show coord 31890 = 31.89 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

theorem q34500 (hp : p.σ = 5) : Q p 34.5 ≤ 2.6002058807e-12 := by
  have hv := (area_bound (x:=34500) (a:=6266570686544913497190915) (b:=6266570686544913497190920) (by decide +kernel)).1
  rw [show coord 34500 = 34.5 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

theorem q35660 (hp : p.σ = 5) : Q p 35.66 ≤ 4.9461938494e-13 := by
  have hv := (area_bound (x:=35660) (a:=6266570686571302309502813) (b:=6266570686571302309502818) (by decide +kernel)).1
  rw [show coord 35660 = 35.66 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

theorem q36080 (hp : p.σ = 5) : Q p 36.08 ≤ 2.6770340978e-13 := by
  have hv := (area_bound (x:=36080) (a:=6266570686574146193186061) (b:=6266570686574146193186066) (by decide +kernel)).1
  rw [show coord 36080 = 36.08 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

theorem q40180 (hp : p.σ = 5) : Q p 40.18 ≤ 4.641077824e-16 := by
  have hv := (area_bound (x:=40180) (a:=6266570686577495439487182) (b:=6266570686577495439487187) (by decide +kernel)).1
  rw [show coord 40180 = 40.18 by norm_num [coord]] at hv
  push_cast at hv
  exact le_trans (tail hp (by norm_num) hv) (by norm_num)

end Debit.Fill

namespace Debit.Fill
open Parameters
variable {p : Parameters}

def twelve (p : Parameters) (z b r : ℝ) := fill p z b r 6.8 12.5 2.02 2 6.2

def strip (p : Parameters) := 0.35*0.43^2*Central.dens p 31.46+
  0.00168*2*(25/31.46)^2*Q p 31.46+5*Q p 35.66

theorem twelve_eq (p : Parameters) (z b r : ℝ) :
    twelve p z b r = Q p z*2 + 6.8^2*(TableBound.Q 4.78*Q p r) +
      12.5^2*TableBound.Q 10.48 + Q p b*6.2 := by
  rw [twelve,fill,show (6.8:ℝ)-2.02=4.78 by norm_num,
    show (12.5:ℝ)-2.02=10.48 by norm_num,mul_assoc (6.8^2)]

theorem twelve_first (hp : p.σ = 5) :
    twelve p 31.22 31.89 23.65 + twelve p 34.5 36.08 27.55 + 6e-20 < 1.064e-9 := by
  rw [twelve_eq,twelve_eq]
  have h₁ := mul_le_mul n478 (q23650 hp) (Q_pos _ _).le (by norm_num)
  have h₂ := mul_le_mul n478 (q27550 hp) (Q_pos _ _).le (by norm_num)
  linarith only [q31220 hp,q31890 hp,q34500 hp,q36080 hp,h₁,h₂,n1048]

theorem twelve_second (hp : p.σ = 5) :
    strip p + twelve p 34.5 40.18 31.37 + 6e-20 < 2.125e-11 := by
  rw [strip,twelve_eq]
  have h₁ := mul_le_mul n478 (q31370 hp) (Q_pos _ _).le (by norm_num)
  linarith only [d3146 hp,q31460 hp,q35660 hp,q34500 hp,q40180 hp,h₁,n1048]

theorem twelve_coeff {z b r a U : ℝ} (ha : r+3 ≤ a)
    (hb : b-r ≤ 9.1) (hs : 0 ≤ b-a) (hu : U ∈ Icc (35.97:ℝ) 44.74)
    (hf : U-b ∈ Icc (3.9:ℝ) 4.6) (hz : |z-a| ≤ b-a) :
    |z-a| ≤ b-a ∧ 0.04*(b-a)^2+0.283 < 2 ∧
    0.04*max ((b-U)^2) ((44-U)^2)+(11+0.76)^2*TableBound.Q 2.02+
      91^2*TableBound.Q 6.8 < 6.2 := by
  have hh := pow_le_pow_left₀ hs (show b-a ≤ 6.1 by linarith only [ha,hb]) 2
  have hm : max ((b-U)^2) ((44-U)^2) ≤ 8.03^2 := by
    apply max_le <;> rw [←sq_abs] <;>
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        (by constructor <;> linarith only [hu.1,hu.2,hf.1,hf.2])) 2
  exact ⟨hz,by linarith only [hh],by linarith only [hm,n202,n680]⟩

theorem wide_coeff {b a U : ℝ} (hb : b ∈ Icc (40.34:ℝ) 40.40)
    (ha : a ∈ Icc (34.90:ℝ) 36.93) (hu : U ∈ Icc (44.68:ℝ) 44.77) :
    |39.65-a| ≤ b-a ∧ U-a ∈ Icc (7.7:ℝ) 10.24 ∧ 0.04*(b-a)^2+0.283 < 1.60 ∧
    0.04*max ((b-U)^2) ((49.4-U)^2)+(10.24+0.76)^2*TableBound.Q 2.30+
      92^2*TableBound.Q 7.7 < 2.5 := by
  have hh := pow_le_pow_left₀ (show 0 ≤ b-a by linarith only [hb.1,ha.2])
    (show b-a ≤ 5.50 by linarith only [ha.1,hb.2]) 2
  have hm : max ((b-U)^2) ((49.4-U)^2) ≤ 4.72^2 := by
    apply max_le <;> rw [←sq_abs] <;>
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        (by constructor <;> linarith only [hu.1,hu.2,hb.1,hb.2])) 2
  refine ⟨abs_le.mpr ?_,⟨?_,?_⟩,by linarith only [hh],by linarith only [hm,n230,n770]⟩
  · constructor <;> linarith only [ha.1,ha.2,hb.1]
  · linarith only [hu.1,ha.2]
  linarith only [hu.2,ha.1]
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZClip
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {z a U l g α x v : ℝ}

def clip (l u y : ℝ) := max l (min y u)

theorem clip_range (hl : l ≤ U) (x : ℝ) : clip l U x ∈ Icc l U :=
  ⟨le_max_left _ _,max_le hl (min_le_right _ _)⟩

theorem clip_smaller (hv : v ∈ Icc l U) (x : ℝ) :
    (v-clip l U x)^2 ≤ (v-x)^2 := by
  unfold clip
  rcases le_total x l with hx|hx
  · rw [min_eq_left (hx.trans (hv.1.trans hv.2)),max_eq_left hx]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hv.1) (sub_le_sub_left hx _) 2
  rw [max_eq_right (le_min hx (hv.1.trans hv.2))]
  rcases le_total x U with hu|hu
  · rw [min_eq_left hu]
  rw [min_eq_right hu,←neg_sq (v-U),←neg_sq (v-x),neg_sub,neg_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hv.2) (sub_le_sub_right hu _) 2

theorem trace_lower (ht : Remote.Policy p T h) (hr : R h a ≤ 0.283) :
    a-0.76 ≤ h a := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) ht.adm.sig.aemeasurable).mpr inferInstance
  have hm : Monotone h := by rw [ht.fit];exact post_mono _
  have hc : Continuous h := by rw [ht.fit];exact post_cont _
  have hi : Integrable (fun z => (a-h (a+z))^2) noise :=
    R_integrable hc (by linarith [p.hs] : 0 ≤ 2*p.σ) ht.recv a
  by_contra! hh
  have he : (∫ _ in Iio 0, (0.76:ℝ)^2 ∂noise) ≤ R h a := by
    refine le_trans ?_ (setIntegral_le_integral (s:=Iio 0) hi (.of_forall fun _ => sq_nonneg _))
    apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Iio
    intro x hx
    have h₀ := hm (show a+x ≤ a from add_le_of_nonpos_right (le_of_lt hx))
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [hh,h₀]) 2
  have hq : noise.real (Iio 0) = 1/2 := by
    rw [←compl_Ici,measureReal_compl measurableSet_Ici,probReal_univ]
    change 1-TableBound.Q 0=_
    rw [TableBound.Q_zero];ring
  rw [setIntegral_const,smul_eq_mul,hq] at he
  linarith only [he,hr]

theorem tail_kernel (hg : 0 < g) (hw : 2 ≤ g*(g-α)) (hl : g ≤ l)
    (hx : -α ≤ x) :
    l^2*gaussianPDFReal (-l) 1 x ≤ g^2*gaussianPDFReal (-g) 1 x := by
  have hd : 0 ≤ l-g := sub_nonneg.mpr hl
  have hk : 2 ≤ g*(g+x) := by
    linarith only [hw,mul_le_mul_of_nonneg_left hx hg.le]
  have hj : l ≤ g*Real.exp (((l+x)^2/2-(g+x)^2/2)/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hg.le)
    linarith only [mul_le_mul_of_nonneg_right hk hd,mul_nonneg hg.le (sq_nonneg (l-g))]
  have he := pow_le_pow_left₀ (hg.le.trans hl) hj 2
  rw [mul_pow,←Real.exp_nat_mul] at he
  have hi := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(l+x)^2/2)).le
  rw [mul_assoc,←Real.exp_add,show ((2:ℕ):ℝ)*(((l+x)^2/2-(g+x)^2/2)/2) + -(l+x)^2/2 =
    -(g+x)^2/2 by push_cast;ring] at hi
  rw [normalize,normalize,W,W,show -l-x= -(l+x) by ring,show -g-x= -(g+x) by ring,
    neg_sq,neg_sq]
  linarith only [mul_le_mul_of_nonneg_left hi norm_pos.le]

theorem false_alarm (hg : 0 < g) (hw : 2 ≤ g*(g-α)) (hl : g ≤ l) :
    l^2*TableBound.Q (l-α) ≤ g^2*TableBound.Q (g-α) := by
  have h₁ := Resolution.tail_integral (-α) (-l)
  have h₂ := Resolution.tail_integral (-α) (-g)
  rw [show -α- -l=l-α by ring] at h₁
  rw [show -α- -g=g-α by ring] at h₂
  rw [←h₁.2,←h₂.2,←integral_const_mul,←integral_const_mul]
  exact setIntegral_mono_on (h₁.1.const_mul _) (h₂.1.const_mul _) measurableSet_Ici
    (fun _ hx => tail_kernel hg hw hl hx)
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZFill
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {a U V l u g G B α β v : ℝ}

def respond (h : ℝ → ℝ) (l u V U α β y : ℝ) :=
  if U-α ≤ y then U else if y ≤ V+β then V else clip l u (h y)

def right (d w : ℝ) := (Ici d).indicator (fun _ => w^2)
def left (d w : ℝ) := (Iic (-d)).indicator (fun _ => w^2)

theorem response_meas (hh : Measurable h) (l u V U α β : ℝ) :
    Measurable (respond h l u V U α β) := by
  apply Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
  unfold clip
  fun_prop

theorem response_range (hl : V ≤ l) (hu : u ≤ U) (hm : l ≤ u) (α β y : ℝ) :
    respond h l u V U α β y ∈ Icc V U := by
  have hh := clip_range hm (h y)
  unfold respond
  split
  · exact ⟨hl.trans (hm.trans hu),le_rfl⟩
  split
  · exact ⟨le_rfl,hl.trans (hm.trans hu)⟩
  exact ⟨hl.trans hh.1,hh.2.trans hu⟩

theorem left_int (d w : ℝ) :
    Integrable (left d w) noise ∧ (∫ x, left d w x ∂noise) = w^2*TableBound.Q d := by
  refine ⟨(integrable_const _).indicator measurableSet_Iic,?_⟩
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  rw [left,integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_comm]
  have he : noise.real (Iic (-d)) = noise.real (Iio (-d)) :=
    congrArg ENNReal.toReal (measure_congr Iio_ae_eq_Iic.symm)
  rw [he,←compl_Ici,measureReal_compl measurableSet_Ici,probReal_univ]
  change w^2*(1-TableBound.Q (-d))=_
  rw [TableBound.Q_neg,sub_sub_cancel]

theorem right_int (d w : ℝ) :
    Integrable (right d w) noise ∧ (∫ x, right d w x ∂noise) = w^2*TableBound.Q d := by
  refine ⟨(integrable_const _).indicator measurableSet_Ici,?_⟩
  rw [right,integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,mul_comm]
  rfl

theorem retained_point (hv : v ∈ Icc l u) (h : ℝ → ℝ) (U V α β z : ℝ) :
    (v-respond h l u V U α β (v+z))^2 ≤ (v-h (v+z))^2 +
      right (U-v-α) (U-v) z + left (v-V-β) (v-V) z := by
  have hr : 0 ≤ right (U-v-α) (U-v) z := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hl : 0 ≤ left (v-V-β) (v-V) z := indicator_nonneg (fun _ _ => sq_nonneg _) _
  unfold respond
  split
  · rename_i hx
    rw [right,indicator_of_mem (show z ∈ Ici (U-v-α) from by rw [mem_Ici];linarith only [hx])]
    linarith only [sq_nonneg (v-h (v+z)),hl]
  split
  · rename_i hx
    rw [left,indicator_of_mem (show z ∈ Iic (-(v-V-β)) from by rw [mem_Iic];linarith only [hx])]
    linarith only [sq_nonneg (v-h (v+z)),hr]
  exact (clip_smaller hv (h (v+z))).trans
    ((le_add_of_nonneg_right hr).trans (le_add_of_nonneg_right hl))

theorem retained (ht : Remote.Policy p T h) (hv : v ∈ Icc l u) (U V α β : ℝ) :
    R (respond h l u V U α β) v ≤ R h v +
      (U-v)^2*TableBound.Q (U-v-α)+(v-V)^2*TableBound.Q (v-V-β) := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) ht.adm.sig.aemeasurable).mpr inferInstance
  have hc : Continuous h := by rw [ht.fit];exact post_cont _
  have hi : Integrable (fun z => (v-h (v+z))^2) noise :=
    R_integrable hc (by linarith [p.hs] : 0 ≤ 2*p.σ) ht.recv v
  obtain ⟨hr,he⟩ := right_int (U-v-α) (U-v)
  obtain ⟨hl,hf⟩ := left_int (v-V-β) (v-V)
  have hh : (∫ z, (v-h (v+z))^2 ∂noise) = R h v := rfl
  have hs : Integrable (fun z => (v-h (v+z))^2 + right (U-v-α) (U-v) z) noise := hi.add hr
  rw [←he,←hf,←hh,←integral_add hi hr,←integral_add hs hl]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((hi.add hr).add hl)
    (.of_forall fun _ => retained_point hv h U V α β _)

structure End (l u V U a g G B α β : ℝ) : Prop where
  low : V ≤ l
  high : u ≤ U
  entry : a ∈ Icc l u
  disjoint : V+β < U-α
  prior : V+β < a
  lower : g ≤ U-a
  upper : U-a ≤ G
  spread : U-V ≤ B

theorem End.terminal_point (e : End l u V U a g G B α β) (hh : Monotone h)
    (ha : a-0.76 ≤ h a) (z : ℝ) :
    (U-respond h l u V U α β (U+z))^2 ≤ left α (G+0.76) z + left g B z := by
  have hi := response_range (h:=h) e.low e.high (e.entry.1.trans e.entry.2) α β (U+z)
  have hl : 0 ≤ left α (G+0.76) z := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hr : 0 ≤ left g B z := indicator_nonneg (fun _ _ => sq_nonneg _) _
  by_cases hs : U+z < a
  · rw [show left g B = (Iic (-g)).indicator (fun _ => B^2) from rfl,indicator_of_mem (show z ∈ Iic (-g) from by
      rw [mem_Iic];linarith only [hs,e.lower])]
    exact le_add_of_nonneg_of_le hl (pow_le_pow_left₀ (sub_nonneg.mpr hi.2)
      ((sub_le_sub_left hi.1 _).trans e.spread) 2)
  have hs' := le_of_not_gt hs
  by_cases hz : U-α ≤ U+z
  · rw [respond,if_pos hz,sub_self,zero_pow (by decide)]
    exact add_nonneg hl hr
  have hm : a-0.76 ≤ respond h l u V U α β (U+z) := by
    rw [respond,if_neg hz,if_neg (not_le.mpr (lt_of_lt_of_le e.prior hs')),clip]
    exact le_max_of_le_right (le_min (ha.trans (hh hs')) (by linarith only [e.entry.2]))
  rw [show left α (G+0.76) = (Iic (-α)).indicator (fun _ => (G+0.76)^2) from rfl,indicator_of_mem (show z ∈ Iic (-α) from by rw [mem_Iic];linarith only [hz])]
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (sub_nonneg.mpr hi.2)
    (by linarith only [hm,e.upper]) 2) hr

theorem End.terminal (e : End l u V U a g G B α β) (ht : Remote.Policy p T h)
    (hr : R h a ≤ 0.283) :
    R (respond h l u V U α β) U ≤ (G+0.76)^2*TableBound.Q α+B^2*TableBound.Q g := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) ht.adm.sig.aemeasurable).mpr inferInstance
  have hm : Monotone h := by rw [ht.fit];exact post_mono _
  obtain ⟨h₁,he⟩ := left_int α (G+0.76)
  obtain ⟨h₂,hf⟩ := left_int g B
  rw [←he,←hf,←integral_add h₁ h₂]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (h₁.add h₂)
    (.of_forall fun _ => e.terminal_point hm (trace_lower ht hr) _)
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZFillRows
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ}
variable {a z b r g g₀ G U V B α β D l u x : ℝ}

def rightPart (a z b r g g₀ G U B α D x : ℝ) :=
  (Ioi z).indicator (fun _ => 0.04*(b-a)^2+0.283) x+
  (Ioi r).indicator (fun _ => g^2*TableBound.Q (g-α)) x+
  g₀^2*TableBound.Q (g₀-α)+
  (Ioi b).indicator (fun _ => 0.04*max ((b-U)^2) ((D-U)^2)+
    (G+0.76)^2*TableBound.Q α+B^2*TableBound.Q g) x

theorem rightPart_integral (p : Parameters) (a z b r g g₀ G U B α D : ℝ) :
    Integrable (rightPart a z b r g g₀ G U B α D) p.source ∧
    (∫ x, rightPart a z b r g g₀ G U B α D x ∂p.source) =
      fill p z b r g g₀ α (0.04*(b-a)^2+0.283)
        (0.04*max ((b-U)^2) ((D-U)^2)+(G+0.76)^2*TableBound.Q α+B^2*TableBound.Q g) := by
  have hi (c d : ℝ) : Integrable ((Ioi c).indicator (fun _ => d)) p.source :=
    (integrable_const _).indicator measurableSet_Ioi
  have hs : Integrable (fun x => (Ioi z).indicator (fun _ => 0.04*(b-a)^2+0.283) x+
      (Ioi r).indicator (fun _ => g^2*TableBound.Q (g-α)) x) p.source := ((hi z (0.04*(b-a)^2+0.283)).add (hi r (g^2*TableBound.Q (g-α))))
  have ht : Integrable (fun x => (Ioi z).indicator (fun _ => 0.04*(b-a)^2+0.283) x+
      (Ioi r).indicator (fun _ => g^2*TableBound.Q (g-α)) x+
      g₀^2*TableBound.Q (g₀-α)) p.source := hs.add (integrable_const (g₀^2*TableBound.Q (g₀-α)))
  unfold rightPart
  refine ⟨ht.add (hi b (0.04*max ((b-U)^2) ((D-U)^2)+(G+0.76)^2*TableBound.Q α+
    B^2*TableBound.Q g)),?_⟩
  rw [integral_add ht (hi _ _),integral_add hs (integrable_const _),
    integral_add (hi _ _) (hi _ _),integral_const,probReal_univ,one_smul,
    integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Ioi,setIntegral_const,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul]
  unfold fill Q
  ring

def retainedPart (U α v : ℝ) := (U-v)^2*TableBound.Q (U-v-α)

structure Side (T h : ℝ → ℝ) (l u V U a g g₀ G B α β r z b D : ℝ) : Prop extends
    End l u V U a g G B α β where
  trace : R h a ≤ 0.283
  gap : 0 < g
  remote : 0 < g₀
  falseGap : 2 ≤ g*(g-α)
  falseRemote : 2 ≤ g₀*(g₀-α)
  first : r ≤ z
  next : z ≤ b
  length : |z-a| ≤ b-a
  radius : 0 < r
  baseline : T 0 ≤ a
  earlier : ∀ x < r, g₀ ≤ U-T x
  middle : ∀ x ∈ Ioo r z, T x ≤ a
  interval : ∀ x ∈ Ico 0 z, T x ∈ Icc l u

def keptValue (T : ℝ → ℝ) (z a x : ℝ) := if x ≤ z then T x else a
def lossLine (a z b x : ℝ) := (Ioi z).indicator (fun _ => 0.04*(b-a)^2+0.283) x

theorem Side.first_rows (s : Side T h l u V U a g g₀ G B α β r z b D) (hx : x ≤ b) :
    row 0.04 (R h) x (keptValue T z a x) ≤
      row 0.04 (R h) x (T x)+lossLine a z b x := by
  unfold keptValue lossLine
  split
  · rename_i hz
    rw [indicator_of_notMem (show x ∉ Ioi z from not_lt.mpr hz),add_zero]
  rename_i hz
  rw [indicator_of_mem (show x ∈ Ioi z from lt_of_not_ge hz)]
  have hh : |a-x| ≤ b-a := by
    rw [abs_le]
    constructor <;> linarith only [hx,hz,(abs_le.mp s.length).1]
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at he
  unfold row
  linarith only [s.trace,he,sq_nonneg (T x-x),R_nn h (T x)]

theorem Side.retained_leak (s : Side T h l u V U a g g₀ G B α β r z b D) (hn : x ≠ r) (hs : x ≠ z) :
    retainedPart U α (keptValue T z a x) ≤
      (Ioi r).indicator (fun _ => g^2*TableBound.Q (g-α)) x + g₀^2*TableBound.Q (g₀-α) := by
  unfold retainedPart keptValue
  rcases le_or_gt x r with hx|hx
  · rw [if_pos (hx.trans s.first),indicator_of_notMem (show x ∉ Ioi r from not_lt.mpr hx),
      zero_add]
    exact false_alarm s.remote s.falseRemote (s.earlier x (lt_of_le_of_ne hx hn))
  rw [indicator_of_mem (show x ∈ Ioi r from hx)]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) measureReal_nonneg)
  apply false_alarm s.gap s.falseGap
  split
  · rename_i hz
    exact s.lower.trans (sub_le_sub_left (s.middle x ⟨hx,lt_of_le_of_ne hz hs⟩) _)
  exact s.lower

theorem Side.terminal_row (s : Side T h l u V U a g g₀ G B α β r z b D)
    (ht : Remote.Policy p T h) (hx : x ∈ Icc b D) :
    row 0.04 (R (respond h l u V U α β)) x U ≤
      0.04*max ((b-U)^2) ((D-U)^2)+(G+0.76)^2*TableBound.Q α+B^2*TableBound.Q g := by
  have he : (U-x)^2 ≤ max ((b-U)^2) ((D-U)^2) := by
    rcases le_or_gt x U with hy|hy
    · apply le_max_of_le_left
      rw [←neg_sq (b-U),neg_sub]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hy) (sub_le_sub_left hx.1 _) 2
    apply le_max_of_le_right
    rw [←neg_sq (U-x),neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hy.le) (sub_le_sub_right hx.2 _) 2
  unfold row
  linarith only [he,s.toEnd.terminal ht s.trace]
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZPair
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Parameters Remote
variable {p : Parameters} {T h : ℝ → ℝ}
variable {a z b r g g₀ G U V B α D l u x a' z' b' r' : ℝ}

def half (T : ℝ → ℝ) (z a b U x : ℝ) := if x ≤ b then keptValue T z a x else U
def both (T : ℝ → ℝ) (z a b U z' a' b' V x : ℝ) :=
  if 0 ≤ x then half T z a b U x else -half (flipLaw T) z' a' b' V (-x)

theorem half_measurable (ht : Measurable T) (z a b U : ℝ) : Measurable (half T z a b U) := by
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) _ measurable_const
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) ht measurable_const

theorem both_measurable (ht : Measurable T) (z a b U z' a' b' V : ℝ) :
    Measurable (both T z a b U z' a' b' V) := by
  apply Measurable.ite (measurableSet_le measurable_const measurable_id) (half_measurable ht ..)
  exact ((half_measurable (ht.comp measurable_neg).neg z' a' b' V).comp measurable_neg).neg

theorem clip_flip (hu : -l ≤ u) (y : ℝ) :
    -clip (-l) u y = clip (-u) l (-y) := by
  unfold clip
  rcases le_or_gt y (-l) with hl|hl
  · rw [min_eq_left (hl.trans hu),max_eq_left hl,min_eq_right (by linarith only [hl]),
      max_eq_right (by linarith only [hu]),neg_neg]
  rw [max_eq_right (le_min hl.le hu),min_eq_left (show -y ≤ l by linarith only [hl])]
  rcases le_total y u with hy|hy
  · rw [min_eq_left hy,max_eq_right (neg_le_neg hy)]
  rw [min_eq_right hy,max_eq_left (neg_le_neg hy)]

theorem respond_flip (hu : -l ≤ u) (hd : -V+α < U-α) (h : ℝ → ℝ) :
    flipLaw (respond h (-l) u (-V) U α α) = respond (flipLaw h) (-u) l (-U) V α α := by
  funext y
  unfold flipLaw respond
  by_cases hx : U-α ≤ -y
  · rw [if_pos hx,if_neg (by linarith only [hd,hx] : ¬V-α ≤ y),
      if_pos (by linarith only [hx] : y ≤ -U+α)]
  rw [if_neg hx,if_neg (by linarith only [hx] : ¬y ≤ -U+α)]
  by_cases hy : -y ≤ -V+α
  · rw [if_pos hy,if_pos (by linarith only [hy] : V-α ≤ y),neg_neg]
  rw [if_neg hy,if_neg (by linarith only [hy] : ¬V-α ≤ y),clip_flip hu]

theorem rightPart_nn (a z b r g g₀ G U B α D x : ℝ) : 0 ≤ rightPart a z b r g g₀ G U B α D x := by
  unfold rightPart TableBound.Q
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact indicator_nonneg (fun _ _ => by positivity) _
  · exact indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) measureReal_nonneg) _
  · exact mul_nonneg (sq_nonneg _) measureReal_nonneg
  exact indicator_nonneg (fun _ _ => add_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (le_max_of_le_left (sq_nonneg _)))
    (mul_nonneg (sq_nonneg _) measureReal_nonneg)) (mul_nonneg (sq_nonneg _) measureReal_nonneg)) _

theorem rightPart_split (hx : x ≤ b) (a z r g g₀ G U B α D : ℝ) :
    rightPart a z b r g g₀ G U B α D x =
      lossLine a z b x + ((Ioi r).indicator (fun _ => g^2*TableBound.Q (g-α)) x +
        g₀^2*TableBound.Q (g₀-α)) := by
  rw [rightPart,indicator_of_notMem (show x ∉ Ioi b from not_lt.mpr hx),add_zero,add_assoc,lossLine]

theorem rightPart_end (hx : b < x) (a z r g g₀ G U B α D : ℝ) :
    0.04*max ((b-U)^2) ((D-U)^2)+(G+0.76)^2*TableBound.Q α+B^2*TableBound.Q g ≤
      rightPart a z b r g g₀ G U B α D x := by
  rw [rightPart,indicator_of_mem (show x ∈ Ioi b from hx)]
  apply le_add_of_nonneg_left
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact indicator_nonneg (fun _ _ => by positivity) _
  · exact indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) measureReal_nonneg) _
  exact mul_nonneg (sq_nonneg _) measureReal_nonneg

theorem rightPart_remote (hx : x ≤ r) (hz : r ≤ z) (hb : z ≤ b) (a g g₀ G U B α D : ℝ) :
    rightPart a z b r g g₀ G U B α D x = g₀^2*TableBound.Q (g₀-α) := by
  rw [rightPart_split (hx.trans (hz.trans hb)),lossLine,
    indicator_of_notMem (show x ∉ Ioi z from not_lt.mpr (hx.trans hz)),
    indicator_of_notMem (show x ∉ Ioi r from not_lt.mpr hx),zero_add,zero_add]

theorem Side.half_score (s : Side T h (-l) u (-V) U a g g₀ G B α α r z b D)
    (t : Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' g g₀ G B α α r' z' b' D)
    (ht : Remote.Policy p T h) (hx : x ∈ Icc 0 D) (hn : x ≠ r) (hs : x ≠ z) :
    row 0.04 (R (respond h (-l) u (-V) U α α)) x (half T z a b U x) ≤
      row 0.04 (R h) x (T x) + rightPart a z b r g g₀ G U B α D x +
      rightPart a' z' b' r' g g₀ G V B α D (-x) := by
  have hr : -x ≤ r' := by linarith only [hx.1,t.radius]
  rw [rightPart_remote hr t.first t.next]
  unfold half
  split
  · rename_i hb
    have hv : keptValue T z a x ∈ Icc (-l) u := by
      unfold keptValue
      split
      · rename_i hz
        exact s.interval x ⟨hx.1,lt_of_le_of_ne hz hs⟩
      exact s.entry
    have hV : g₀ ≤ keptValue T z a x- -V := by
      unfold keptValue
      split
      · have hw := t.earlier (-x) (by linarith only [hx.1,t.radius])
        rw [flipLaw,neg_neg] at hw
        linarith only [hw]
      have hw := t.earlier 0 t.radius
      rw [flipLaw,neg_zero] at hw
      linarith only [hw,s.baseline]
    have hh := retained ht hv U (-V) α α
    have he := false_alarm t.remote t.falseRemote hV
    have hk := s.retained_leak hn hs
    have h₁ := s.first_rows hb
    rw [rightPart_split hb]
    unfold retainedPart at hk
    unfold row at h₁ ⊢
    linarith only [he,hk,h₁,hh]
  rename_i hb
  have h₁ := s.terminal_row ht (show x ∈ Icc b D from ⟨(lt_of_not_ge hb).le,hx.2⟩)
  have h₂ := rightPart_end (lt_of_not_ge hb) a z r g g₀ G U B α D
  exact (h₁.trans h₂).trans ((le_add_of_nonneg_left (add_nonneg (mul_nonneg (by norm_num)
    (sq_nonneg _)) (R_nn h (T x)))).trans (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) measureReal_nonneg)))
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZBoth
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Parameters Remote
variable {p : Parameters} {T h : ℝ → ℝ}
variable {a z b r g g₀ G U V B α D l u x a' z' b' r' : ℝ}

theorem Side.half_bound (s : Side T h (-l) u (-V) U a g g₀ G B α α r z b D)
    (hx : 0 ≤ x) (hs : x ≠ z) : half T z a b U x ∈ Icc (-V) U := by
  have hh := s.low.trans (s.entry.1.trans (s.entry.2.trans s.high))
  unfold half keptValue
  split
  · split
    · rename_i hz
      have hm := s.interval x ⟨hx,lt_of_le_of_ne hz hs⟩
      exact ⟨s.low.trans hm.1,hm.2.trans s.high⟩
    exact ⟨s.low.trans s.entry.1,s.entry.2.trans s.high⟩
  exact ⟨hh,le_rfl⟩

theorem side_risk (hh : Measurable h) (x v : ℝ) :
    row 0.04 (R (flipLaw h)) x v = row 0.04 (R h) (-x) (-v) := by
  rw [row,row,reflect_risk hh]
  ring

theorem mirror_twice (h : ℝ → ℝ) : flipLaw (flipLaw h) = h := by
  ext x
  simp only [flipLaw,neg_neg]

theorem Side.both_score (s : Side T h (-l) u (-V) U a g g₀ G B α α r z b D)
    (t : Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' g g₀ G B α α r' z' b' D)
    (ht : Remote.Policy p T h) (hx : x ∈ Icc (-D) D) (hn : x ≠ r) (hs : x ≠ z)
    (hn' : -x ≠ r') (hs' : -x ≠ z') :
    row 0.04 (R (respond h (-l) u (-V) U α α)) x (both T z a b U z' a' b' V x) ≤
      row 0.04 (R h) x (T x) + rightPart a z b r g g₀ G U B α D x +
        rightPart a' z' b' r' g g₀ G V B α D (-x) := by
  unfold both
  split
  · rename_i hm
    exact s.half_score t ht ⟨hm,hx.2⟩ hn hs
  rename_i hm
  have hh := t.half_score (by rw [mirror_twice,mirror_twice];exact s) (reflect_policy ht)
    (show -x ∈ Icc 0 D from ⟨by linarith only [hm],by linarith only [hx.1]⟩) hn' hs'
  rw [←respond_flip (s.entry.1.trans s.entry.2) s.disjoint h,
    side_risk (response_meas ht.adm.recv ..),side_risk ht.adm.recv,flipLaw,neg_neg,neg_neg,
    add_right_comm] at hh
  exact hh

theorem bounded_policy {S H : ℝ → ℝ} (hs : Measurable S) (hh : Measurable H)
    (hS : ∀ᵐ x ∂p.source.restrict (Icc (-D) D), S x ∈ Icc (-V) U)
    (hH : ∀ y, H y ∈ Icc (-V) U) :
    Admissible (p.source.restrict (Icc (-D) D)) S H := by
  refine ⟨hs,hh,?_,?_⟩
  · refine (integrable_const ((|V|+|U|+D)^2)).mono'
      ((hs.sub measurable_id).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hS,ae_restrict_mem measurableSet_Icc] with x hx hd
    change ‖(S x-x)^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add (abs_le.mpr
      (by constructor <;> linarith only [hx.1,hx.2,le_abs_self U,le_abs_self V,
        abs_nonneg U,abs_nonneg V])) (abs_le.mpr hd))
  have hp : ∀ᵐ q ∂(p.source.restrict (Icc (-D) D)).prod noise, S q.1 ∈ Icc (-V) U := by
    apply (Measure.ae_prod_iff_ae_ae ((hs.comp measurable_fst) measurableSet_Icc)).mpr
    filter_upwards [hS] with x hx
    exact .of_forall fun _ => hx
  have hm : Measurable (squareErr S H) := by unfold squareErr;fun_prop
  refine (integrable_const ((U+V)^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hp] with q hq
  have hy := hH (S q.1+q.2)
  rw [squareErr,Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    (by constructor <;> linarith only [hy.1,hy.2,hq.1,hq.2])) 2

theorem Side.both_adm (s : Side T h (-l) u (-V) U a g g₀ G B α α r z b D)
    (t : Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' g g₀ G B α α r' z' b' D)
    (ht : Remote.Policy p T h) :
    Admissible (p.source.restrict (Icc (-D) D)) (both T z a b U z' a' b' V)
      (respond h (-l) u (-V) U α α) := by
  refine bounded_policy (both_measurable ht.adm.sig ..) (response_meas ht.adm.recv ..) ?_
    (response_range s.low s.high (s.entry.1.trans s.entry.2) α α)
  have hn (w : ℝ) : ∀ᵐ x ∂p.source, x ≠ w := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae (hn z),ae_restrict_of_ae (hn (-z'))] with x hx hx'
  unfold both
  split
  · rename_i hm
    exact s.half_bound hm hx
  rename_i hm
  have hh := t.half_bound (show 0 ≤ -x from by linarith only [hm]) (by
    intro he;apply hx';rw [←he,neg_neg])
  exact ⟨neg_le_neg hh.2,by linarith only [hh.1]⟩
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZCost
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Parameters Remote
variable {p : Parameters} {T h : ℝ → ℝ}
variable {a z b r g g₀ G U V B α D l u a' z' b' r' : ℝ}

theorem part_measurable (a z b r g g₀ G U B α D : ℝ) :
    Measurable (rightPart a z b r g g₀ G U B α D) := by
  exact (((measurable_const.indicator measurableSet_Ioi).add
    (measurable_const.indicator measurableSet_Ioi)).add measurable_const).add
    (measurable_const.indicator measurableSet_Ioi)

set_option backward.isDefEq.respectTransparency false in
theorem apply_charge {S H A F : ℝ → ℝ} (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04)
    (hS : Admissible (p.source.restrict (Icc (-D) D)) S H)
    (ha : Integrable A p.source) (hf : Integrable F p.source) (hm : Measurable F)
    (hA : ∀ x, 0 ≤ A x) (hF : ∀ x, 0 ≤ F x)
    (he : ∀ᵐ x ∂p.source.restrict (Icc (-D) D),
      row 0.04 (R H) x (S x) ≤ row 0.04 (R h) x (T x)+A x+F (-x)) :
    J (p.source.restrict (Icc (-D) D)) 0.04 S H ≤
      p.optimum + (∫ x, A x ∂p.source) + (∫ x, F x ∂p.source) := by
  let X := fun x => row 0.04 (R h) x (T x)
  have hi : Integrable X p.source := (ht.adm.effort.const_mul _).add ht.adm.est.integral_prod_left
  have hu : (∫ x, X x ∂p.source) = p.optimum := by
    unfold X
    rw [←ht.best,cost,J_row ht.adm,hk]
  have hb : Integrable (fun x => F (-x)) p.source := by
    have hh : Integrable F (p.source.map (fun x => -x)) := by rw [source,reflect_map];exact hf
    exact hh.comp_measurable measurable_neg
  have hv : (∫ x, F (-x) ∂p.source) = ∫ x, F x ∂p.source := reflect_int _ hm
  have hia : Integrable (fun x => X x + A x) p.source := hi.add ha
  have hib : Integrable (fun x => X x + A x + F (-x)) p.source := hia.add hb
  rw [finite_J_row hS,←hu,←hv,←integral_add hi ha,←integral_add hia hb]
  refine le_trans (integral_mono_of_nonneg ?_ hib.integrableOn he)
    (setIntegral_le_integral hib ?_)
  · exact .of_forall fun _ => add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (R_nn _ _)
  exact .of_forall fun x => add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (sq_nonneg _)) (R_nn _ _)) (hA x)) (hF _)

def total (p : Parameters) (a z b r g g₀ G U B α D : ℝ) :=
  fill p z b r g g₀ α (0.04*(b-a)^2+0.283)
    (0.04*max ((b-U)^2) ((D-U)^2)+(G+0.76)^2*TableBound.Q α+B^2*TableBound.Q g)

theorem Side.cost (s : Side T h (-l) u (-V) U a g g₀ G B α α r z b D)
    (t : Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' g g₀ G B α α r' z' b' D)
    (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04) :
    J (p.source.restrict (Icc (-D) D)) 0.04 (both T z a b U z' a' b' V)
      (respond h (-l) u (-V) U α α) ≤ p.optimum +
      total p a z b r g g₀ G U B α D + total p a' z' b' r' g g₀ G V B α D := by
  obtain ⟨ha,he⟩ := rightPart_integral p a z b r g g₀ G U B α D
  obtain ⟨hf,hf'⟩ := rightPart_integral p a' z' b' r' g g₀ G V B α D
  rw [total,total,←he,←hf']
  apply apply_charge ht hk (s.both_adm t ht) ha hf (part_measurable ..)
    (fun _ => rightPart_nn ..) (fun _ => rightPart_nn ..)
  have hn (w : ℝ) : ∀ᵐ x ∂p.source, x ≠ w := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (hn r),
    ae_restrict_of_ae (hn z),ae_restrict_of_ae (hn (-r')),ae_restrict_of_ae (hn (-z'))]
      with x hx hr hz hr' hz'
  exact s.both_score t ht hx hr hz (fun e => hr' (by rw [←e,neg_neg]))
    (fun e => hz' (by rw [←e,neg_neg]))
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZPlus
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Parameters Remote
variable {p : Parameters} {T h : ℝ → ℝ} {a z b r g g₀ G U V B α β D l u x y v : ℝ}

def plus (h : ℝ → ℝ) (l u U α y : ℝ) :=
  if U-α ≤ y then U else clip l u (h y)

theorem plus_meas (hh : Measurable h) (l u U α : ℝ) : Measurable (plus h l u U α) := by
  apply Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
  unfold clip
  fun_prop

theorem plus_range (hu : u ≤ U) (hl : l ≤ u) (α y : ℝ) : plus h l u U α y ∈ Icc l U := by
  unfold plus
  split
  · exact ⟨hl.trans hu,le_rfl⟩
  have hh := clip_range hl (h y)
  exact ⟨hh.1,hh.2.trans hu⟩

theorem plus_ge (hv : V ≤ l) (hl : l ≤ u) (h : ℝ → ℝ) (U α β y : ℝ) :
    respond h l u V U α β y ≤ plus h l u U α y := by
  unfold respond plus
  split
  · exact le_rfl
  split
  · exact hv.trans (clip_range hl _).1
  exact le_rfl

theorem plus_part (ht : Policy p T h) (hv : v ∈ Icc l u) (U α : ℝ) :
    R (plus h l u U α) v ≤ R h v + retainedPart U α v := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) ht.adm.sig.aemeasurable).mpr inferInstance
  have hc : Continuous h := by rw [ht.fit];exact post_cont _
  have hi : Integrable (fun z => (v-h (v+z))^2) noise :=
    R_integrable hc (by linarith [p.hs] : 0 ≤ 2*p.σ) ht.recv v
  obtain ⟨hr,he⟩ := right_int (U-v-α) (U-v)
  have hh : (∫ z, (v-h (v+z))^2 ∂noise) = R h v := rfl
  rw [retainedPart,←he,←hh,←integral_add hi hr]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.add hr)
    (.of_forall fun z => ?_)
  change (v-plus h l u U α (v+z))^2 ≤ (v-h (v+z))^2 + right (U-v-α) (U-v) z
  unfold plus
  split
  · rename_i hx
    rw [right,indicator_of_mem (show z ∈ Ici (U-v-α) from by rw [mem_Ici];linarith only [hx])]
    linarith only [sq_nonneg (v-h (v+z))]
  exact (clip_smaller hv (h (v+z))).trans
    (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => sq_nonneg _) _))

theorem End.plus_terminal (e : End l u V U a g G B α β) (ht : Policy p T h) (hr : R h a ≤ 0.283) :
    R (plus h l u U α) U ≤ (G+0.76)^2*TableBound.Q α+B^2*TableBound.Q g := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) ht.adm.sig.aemeasurable).mpr inferInstance
  have hm : Monotone h := by rw [ht.fit];exact post_mono _
  obtain ⟨h₁,he⟩ := left_int α (G+0.76)
  obtain ⟨h₂,hf⟩ := left_int g B
  rw [←he,←hf,←integral_add h₁ h₂]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (h₁.add h₂)
    (.of_forall fun z => le_trans ?_ (e.terminal_point hm (trace_lower ht hr) z))
  have hu := e.entry.1.trans e.entry.2
  exact pow_le_pow_left₀ (sub_nonneg.mpr (plus_range e.high hu α (U+z) (h:=h)).2)
    (sub_le_sub_left (plus_ge e.low hu h U α β (U+z)) _) 2

theorem Side.plus_score (s : Side T h l u V U a g g₀ G B α β r z b D)
    (ht : Policy p T h) (hx : x ∈ Icc 0 D) (hn : x ≠ r) (hs : x ≠ z) :
    row 0.04 (R (plus h l u U α)) x (half T z a b U x) ≤
      row 0.04 (R h) x (T x) + rightPart a z b r g g₀ G U B α D x := by
  unfold half
  split
  · rename_i hb
    have hv : keptValue T z a x ∈ Icc l u := by
      unfold keptValue
      split
      · rename_i hz
        exact s.interval x ⟨hx.1,lt_of_le_of_ne hz hs⟩
      exact s.entry
    have h₁ := s.first_rows hb
    rw [rightPart_split hb]
    unfold row at h₁ ⊢
    linarith only [h₁,s.retained_leak hn hs,plus_part ht hv U α]
  rename_i hb
  have he : (U-x)^2 ≤ max ((b-U)^2) ((D-U)^2) := by
    rcases le_or_gt x U with hy|hy
    · apply le_max_of_le_left
      rw [←neg_sq (b-U),neg_sub]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hy) (sub_le_sub_left (lt_of_not_ge hb).le _) 2
    apply le_max_of_le_right
    rw [←neg_sq (U-x),neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hy.le) (sub_le_sub_right hx.2 _) 2
  unfold row
  linarith only [R_nn h (T x),sq_nonneg (T x-x),he,s.toEnd.plus_terminal ht s.trace,
    rightPart_end (lt_of_not_ge hb) a z r g g₀ G U B α D]
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZStripCharge
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Parameters Central
variable {p : Parameters} {b w x : ℝ}

def oblong (w b : ℝ) := (Ioc (min w b) (max w b)).indicator (fun x => 0.70*|x-w|)
def near := (Ioc (31.46:ℝ) 44).indicator (fun x => 0.00168*(x-31.46)^2)
def late := (Ioi (35.66:ℝ)).indicator (fun _ => (5:ℝ))
def stripCost (w b x : ℝ) := oblong w b x + near x + late x

theorem oblong_nn (w b x : ℝ) : 0 ≤ oblong w b x := indicator_nonneg (fun _ _ => by positivity) _
theorem near_nn (x : ℝ) : 0 ≤ near x := indicator_nonneg (fun _ _ => by positivity) _
theorem late_nn (x : ℝ) : 0 ≤ late x := indicator_nonneg (fun _ _ => by norm_num) _
theorem strip_nn (w b x : ℝ) : 0 ≤ stripCost w b x :=
  add_nonneg (add_nonneg (oblong_nn ..) (near_nn _)) (late_nn _)

theorem oblong_int (p : Parameters) (w b : ℝ) : Integrable (oblong w b) p.source := by
  rw [oblong,integrable_indicator_iff measurableSet_Ioc]
  exact (show Continuous (fun x => 0.70*|x-w|) by fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem near_int (p : Parameters) : Integrable near p.source :=
  (integrable_indicator_iff measurableSet_Ioc).mpr ((Source.sample p _ _).const_mul _)

theorem late_int (p : Parameters) : Integrable late p.source :=
  (integrable_const _).indicator measurableSet_Ioi

theorem strip_meas (w b : ℝ) : Measurable (stripCost w b) := by
  have hm : Measurable (oblong w b) :=
    (show Measurable (fun x => 0.70*|x-w|) by fun_prop).indicator measurableSet_Ioc
  have hn : Measurable near :=
    (show Measurable (fun x : ℝ => 0.00168*(x-31.46)^2) by fun_prop).indicator measurableSet_Ioc
  exact (hm.add hn).add (measurable_const.indicator measurableSet_Ioi)

theorem strip_int (p : Parameters) (w b : ℝ) : Integrable (stripCost w b) p.source :=
  ((oblong_int p w b).add (near_int p)).add (late_int p)

theorem strip_primitive (w b : ℝ) :
    (∫ x in min w b..max w b, 0.70*|x-w|) = 0.35*(b-w)^2 := by
  have hd (x : ℝ) : HasDerivAt (fun y => 0.35*(y-w)^2) (0.70*(x-w)) x := by
    convert (((hasDerivAt_id' x).sub_const w).pow 2).const_mul 0.35 using 1
    ring
  have hh (c d : ℝ) : (∫ x in c..d, 0.70*(x-w)) = 0.35*(d-w)^2-0.35*(c-w)^2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rcases le_total w b with h|h
  · rw [min_eq_left h,max_eq_right h]
    refine (intervalIntegral.integral_congr (g:=fun x => 0.70*(x-w)) ?_).trans ?_
    · intro x hx
      rw [uIcc_of_le h] at hx
      simp only [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    rw [hh]
    ring
  rw [min_eq_right h,max_eq_left h]
  refine (intervalIntegral.integral_congr (g:=fun x => -(0.70*(x-w))) ?_).trans ?_
  · intro x hx
    rw [uIcc_of_le h] at hx
    simp only [abs_of_nonpos (sub_nonpos.mpr hx.2),mul_neg]
  rw [intervalIntegral.integral_neg,hh]
  ring

theorem oblong_total (hp : p.σ = 5) (hw : 31.46 ≤ w) (hb : 31.46 ≤ b) (hd : |w-b| ≤ 0.43) :
    (∫ x, oblong w b x ∂p.source) ≤ 0.35*0.43^2*dens p 31.46 := by
  have hl : min w b ≤ max w b := min_le_max
  have hc := continuous_dens hp
  rw [oblong,integral_indicator measurableSet_Ioc,integrate_density p _ hl]
  refine le_trans (b:=∫ x in min w b..max w b, 0.70*|x-w| *dens p 31.46)
    (intervalIntegral.integral_mono_on hl (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_) ?_
  · intro x hx
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [dens_eq hp,dens_eq hp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by
      linarith only [pow_le_pow_left₀ (by norm_num) ((le_min hw hb).trans hx.1) 2])
  rw [intervalIntegral.integral_mul_const,strip_primitive]
  apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg ..)
  rw [abs_sub_comm] at hd
  linarith only [sq_abs (b-w),pow_le_pow_left₀ (abs_nonneg _) hd 2]

theorem near_total (hp : p.σ = 5) :
    (∫ x, near x ∂p.source) ≤ 0.00168*2*(25/31.46)^2*Q p 31.46 := by
  have h : (31.46:ℝ) < 44 := by norm_num
  have he := (Source.second_moment hp (by norm_num) h).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Source.mean_nonneg _ h)
      (Source.range hp (by norm_num) h) 2) (by norm_num))
  have hm : Source.mass p 31.46 44 ≤ Q p 31.46 := measureReal_mono Ioc_subset_Ioi_self
  rw [near,integral_indicator measurableSet_Ioc,integral_const_mul,(Source.normalized p h).2]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul he hm (Source.pos _ h).le (by positivity))
    (by norm_num)) (by ring_nf;exact le_rfl)

theorem strip_total (hp : p.σ = 5) (hw : 31.46 ≤ w) (hb : 31.46 ≤ b) (hd : |w-b| ≤ 0.43) :
    (∫ x, stripCost w b x ∂p.source) ≤ strip p := by
  have hi : Integrable (fun x => oblong w b x+near x) p.source :=
    (oblong_int p w b).add (near_int p)
  rw [strip,show stripCost w b = fun x => oblong w b x + near x + late x from rfl,
    integral_add hi (late_int p),integral_add (oblong_int p w b) (near_int p)]
  refine add_le_add (add_le_add (oblong_total hp hw hb hd) (near_total hp)) ?_
  rw [late,integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_comm]
  exact le_rfl
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZStripRows
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Parameters Remote
variable {p : Parameters} {T h f g : ℝ → ℝ} {b w x l u : ℝ}

structure Strip (p : Parameters) (T h f g : ℝ → ℝ) (w b : ℝ) : Prop where
  policy : Policy p T h
  cost : p.k^2 = 0.04
  start : w ∈ Icc (31.46:ℝ) 32.56
  edge : 31.46 ≤ b
  shift : |w-b| ≤ 0.43
  trace : g w-f w ≤ 8.37
  before : Branch f (w-0.43) w
  after : Branch g w (w+4.2)
  left : EqOn T f (Ioo (w-0.43) w)
  right : EqOn T g (Ioo w (w+4.2))
  first : Opt (p.k^2) (R h) w (f w)
  second : Opt (p.k^2) (R h) w (g w)
  risk : R h (g w) ≤ 0.283
  offset : g w-w ∈ Icc (1.9:ℝ) 5.85

def past (T : ℝ → ℝ) (w b a A x : ℝ) := if x ≤ b then keptValue T w a x else A

theorem Strip.straddle (s : Strip p T h f g w b) (hx : x ∈ Ioc (min w b) (max w b)) :
    extra p h (past T w b (f w) (g w) x) x ≤ 0.70*|x-w| := by
  rcases le_or_gt w b with hb|hb
  · rw [min_eq_left hb,max_eq_right hb] at hx
    have hy : x < w+4.2 := by linarith only [hx.2,(abs_le.mp s.shift).1]
    rw [past,if_pos hx.2,keptValue,if_neg (not_le.mpr hx.1),abs_of_pos (sub_pos.mpr hx.1)]
    have hh := (bracket s.policy s.cost hx.1.le (f w)).2
    have he := s.right (show x ∈ Ioo w (w+4.2) from ⟨hx.1,hy⟩)
    have hu : 0.08*(T x-f w) ≤ 0.70 := by
      have hm := (s.after.difference (x:=w) le_rfl hy.le hx.1.le).2
      linarith only [s.trace,he,hm,hx.2,(abs_le.mp s.shift).1]
    have h₀ : extra p h (f w) w = 0 := by
      rw [extra,minimum_achieved (T:=fun _ => f w) s.first,sub_self]
    linarith only [hh,h₀,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hx.1.le)]
  rw [min_eq_right hb.le,max_eq_left hb.le] at hx
  rw [past,if_neg (not_le.mpr hx.1),abs_of_nonpos (sub_nonpos.mpr hx.2)]
  have h₀ : extra p h (g w) w = 0 := by
    rw [extra,minimum_achieved (T:=fun _ => g w) s.second,sub_self]
  rcases hx.2.eq_or_lt with he|he
  · rw [he,h₀,sub_self,neg_zero,mul_zero]
  have hy : w-0.43 < x := by linarith only [hx.1,(abs_le.mp s.shift).2]
  have hh := (bracket s.policy s.cost hx.2 (g w)).1
  have hr := s.left (show x ∈ Ioo (w-0.43) w from ⟨hy,he⟩)
  have hu : 0.08*(g w-T x) ≤ 0.70 := by
    have hm := (s.before.difference hy.le (y:=w) le_rfl hx.2).2
    linarith only [s.trace,hr,hm,hy]
  linarith only [hh,h₀,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hx.2)]

theorem Strip.persistent (s : Strip p T h f g w b) (hx : x ∈ Icc w (w+4.2)) :
    extra p h (g w) x ≤ 0.00168*(x-w)^2 := by
  have hi : IntervalIntegrable (fun y => T y-g w) volume w x :=
    (mono_choice p.Kpos s.policy.opt).intervalIntegrable.sub intervalIntegrable_const
  have ht : IntervalIntegrable (fun y => 0.042*(y-w)) volume w x :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hd (y : ℝ) : HasDerivAt (fun z => 0.021*(z-w)^2) (0.042*(y-w)) y := by
    convert (((hasDerivAt_id' y).sub_const w).pow 2).const_mul 0.021 using 1
    ring
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo hx.1 hi ht
    (fun y hy => by
      rw [s.right ⟨hy.1,hy.2.trans_le hx.2⟩]
      exact (s.after.difference le_rfl (hy.2.le.trans hx.2) hy.1.le).2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) ht] at hh
  rw [extra_integral s.policy s.cost hx.1 s.second]
  linarith only [hh]

theorem Strip.final (s : Strip p T h f g w b) (hx : x ∈ Icc (w+4.2) 44) :
    extra p h (g w) x ≤ 5 := by
  have hu : |g w-x| ≤ 10.64 :=
    abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2,s.offset.1,s.offset.2,s.start.1])
  rw [extra,minimum_achieved (s.policy.opt x),s.cost,row,row]
  linarith only [pow_le_pow_left₀ (abs_nonneg _) hu 2,sq_abs (g w-x),s.risk,
    sq_nonneg (T x-x),R_nn h (T x)]

theorem Strip.rows (s : Strip p T h f g w b) (hx : x ≤ 44) :
    row 0.04 (R h) x (past T w b (f w) (g w) x) ≤ row 0.04 (R h) x (T x)+stripCost w b x := by
  rcases le_or_gt x (min w b) with hm|hm
  · rw [past,if_pos (hm.trans (min_le_right _ _)),keptValue,if_pos (hm.trans (min_le_left _ _))]
    exact le_add_of_nonneg_right (strip_nn ..)
  rw [←s.cost,←minimum_achieved (s.policy.opt x),←sub_le_iff_le_add']
  change extra p h (past T w b (f w) (g w) x) x ≤ _
  rcases le_or_gt x (max w b) with hb|hb
  · have he : oblong w b x = 0.70*|x-w| := indicator_of_mem (show x ∈ Ioc (min w b)
      (max w b) from ⟨hm,hb⟩) _
    rw [stripCost,he]
    exact ((s.straddle ⟨hm,hb⟩).trans (le_add_of_nonneg_right (near_nn _))).trans
      (le_add_of_nonneg_right (late_nn _))
  have hw : w < x := (le_max_left _ _).trans_lt hb
  rw [past,if_neg (not_le.mpr ((le_max_right _ _).trans_lt hb)),stripCost]
  rcases le_or_gt x (w+4.2) with hc|hc
  · have hl := s.start.1.trans_lt hw
    have he : near x = 0.00168*(x-31.46)^2 := indicator_of_mem
      (show x ∈ Ioc (31.46:ℝ) 44 from ⟨hl,hx⟩) _
    rw [he]
    exact ((s.persistent ⟨hw.le,hc⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hw.le)
        (sub_le_sub_left s.start.1 _) 2) (by norm_num))).trans
      ((le_add_of_nonneg_left (oblong_nn ..)).trans (le_add_of_nonneg_right (late_nn _)))
  have he : late x = 5 := indicator_of_mem (show x ∈ Ioi (35.66:ℝ) from by
    rw [mem_Ioi];linarith only [hc,s.start.1]) _
  rw [he]
  exact (s.final ⟨hc.le,hx⟩).trans (le_add_of_nonneg_left (add_nonneg (oblong_nn ..) (near_nn _)))
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZStages
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Parameters Remote
variable {p : Parameters} {T h : ℝ → ℝ}
variable {a z b r g g₀ G U V B α D l u a' z' b' r' θ I j d e w : ℝ}

theorem total_le {z₀ b₀ r₀ A C : ℝ} (hz : z₀ ≤ z) (hb : b₀ ≤ b) (hr : r₀ ≤ r)
    (h₁ : 0.04*(b-a)^2+0.283 ≤ A)
    (h₂ : 0.04*max ((b-U)^2) ((D-U)^2)+(G+0.76)^2*TableBound.Q α+B^2*TableBound.Q g ≤ C)
    (p : Parameters) (g₀ : ℝ) :
    total p a z b r g g₀ G U B α D ≤ fill p z₀ b₀ r₀ g g₀ α A C := by
  have hm (x y : ℝ) (he : x ≤ y) : Q p y ≤ Q p x := measureReal_mono (Ioi_subset_Ioi he)
  have hu : 0 ≤ 0.04*max ((b-U)^2) ((D-U)^2)+(G+0.76)^2*TableBound.Q α+B^2*TableBound.Q g :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (le_max_of_le_left (sq_nonneg _)))
      (mul_nonneg (sq_nonneg _) measureReal_nonneg)) (mul_nonneg (sq_nonneg _) measureReal_nonneg)
  unfold total fill
  exact add_le_add (add_le_add (add_le_add (mul_le_mul (hm _ _ hz) h₁ (by positivity)
    (Q_pos _ _).le) (mul_le_mul_of_nonneg_left (hm _ _ hr)
      (mul_nonneg (sq_nonneg _) measureReal_nonneg))) le_rfl)
    (mul_le_mul (hm _ _ hb) h₂ hu (Q_pos _ _).le)

structure Bounds (a z b r U z₀ b₀ r₀ : ℝ) : Prop where
  first : z₀ ≤ z
  edge : b₀ ≤ b
  start : r₀ ≤ r
  base : r+3 ≤ a
  span : b-r ≤ 9.1
  constant : U ∈ Icc (35.97:ℝ) 44.74
  offset : U-b ∈ Icc (3.9:ℝ) 4.6

theorem Bounds.cost {z₀ b₀ r₀ : ℝ} (hb : Bounds a z b r U z₀ b₀ r₀)
    (hx : |z-a| ≤ b-a) (p : Parameters) :
    total p a z b r 6.8 12.5 11 U 91 2.02 44 ≤ twelve p z₀ b₀ r₀ := by
  have hh := twelve_coeff hb.base hb.span ((abs_nonneg _).trans hx) hb.constant hb.offset hx
  exact total_le hb.first hb.edge hb.start hh.2.1.le hh.2.2.le p 12.5

structure Wide (a b r U : ℝ) : Prop where
  first : 31.59 ≤ r
  edge : b ∈ Icc (40.34:ℝ) 40.40
  trace : a ∈ Icc (34.90:ℝ) 36.93
  final : U ∈ Icc (44.68:ℝ) 44.77

theorem Wide.cost (hb : Wide a b r U) (p : Parameters) :
    total p a 39.65 b r 7.7 14 10.24 U 92 2.30 49.4 ≤ wide p := by
  have hh := wide_coeff hb.edge hb.trace hb.final
  exact total_le le_rfl hb.edge.1 hb.first hh.2.2.1.le hh.2.2.2.le p 14

def firstEnergy (θ d e w : ℝ) := pen θ + Switches.energy d e w
def nextEnergy (θ d e w : ℝ) := 1e-7*(θ-phase)^2 + Switches.energy d e w

theorem arc_input (hi : p.optimum ≤ I) (hj : I+1.1e-16+pen θ ≤ j)
    {δ : ℝ} (hc : I-p.optimum+Switches.energy d e w ≤ I-j+6e-20+δ) :
    firstEnergy θ d e w ≤ 6e-20+δ := by unfold firstEnergy;linarith only [hi,hj,hc]

theorem wide_input (hi : p.optimum ≤ I) (hj : I-4.324e-23+1e-7*(θ-phase)^2 ≤ j)
    {δ : ℝ} (hc : I-p.optimum+Switches.energy d e w ≤ I-j+6e-20+δ) :
    nextEnergy θ d e w ≤ 6e-20+δ+1e-19 := by unfold nextEnergy;linarith only [hi,hj,hc]

def variation (p : Parameters) (L : ℝ) (P S : ℝ → ℝ) (j d e dc ζ η : ℝ) : Prop :=
  ∃ A, A^2 = η^2+2.3*(5e-11)^2*Real.sqrt (d^2+e^2) ∧
    Gram p L P S j d e (Real.sqrt (d^2+e^2)) A dc ζ

theorem stage12 (s : Side T h (-l) u (-V) U a 6.8 12.5 11 91 2.02 2.02 r z b 44)
    (t : Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' 6.8 12.5 11 91 2.02 2.02 r' z' b' 44)
    (hs : Bounds a z b r U 34.5 36.08 27.55) (ht : Bounds a' z' b' r' V 31.22 31.89 23.65)
    (hT : Remote.Policy p T h) (hk : p.k^2 = 0.04) (hp : p.σ = 5)
    (hi : p.optimum ≤ I) (hj : I+1.1e-16+pen θ ≤ j)
    (hθ : 0 ≤ θ) (he : θ ≤ 3.356) (c : Rows.Twelve.Cut → ℝ) (n : Rows.Twelve.Panel)
    (hc : Rows.Twelve.Moved c (Arc.argument θ))
    (hu : Rows.Twelve.Eligible p c (Arc.argument θ) (both T z a b U z' a' b' V))
    (hv : variation p 44 (Rows.Twelve.piecewise n c (Arc.argument θ))
      (both T z a b U z' a' b' V) j d e 1.35 1e-11 1e-12) :
    |θ-phase| < 0.12 := by
  let δ := twelve p 31.22 31.89 23.65 + twelve p 34.5 36.08 27.55
  have hh : Costs p 44 (Rows.Twelve.piecewise n c (Arc.argument θ))
      (both T z a b U z' a' b' V) j d e 1.35 1e-11 1e-12 δ := by
    refine ⟨hv,_,s.both_adm t hT,(s.cost t hT hk).trans ?_⟩
    unfold δ
    linarith only [ht.cost t.length p,hs.cost s.length p]
  have hm := arc_input hi hj (Rows.Twelve.compare_arc hp hθ he hc hu n hh)
  apply initial_phase hθ he
    (lt_of_le_of_lt hm ?_)
  exact (add_comm _ _).trans_lt (twelve_first hp)

theorem stage13 (s : Side T h (-l) u (-V) U a 7.7 14 10.24 92 2.30 2.30 r 39.65 b 49.4)
    (t : Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' 7.7 14 10.24 92 2.30 2.30 r' 39.65 b' 49.4)
    (hs : Wide a b r U) (ht : Wide a' b' r' V)
    (hT : Remote.Policy p T h) (hk : p.k^2 = 0.04) (hp : p.σ = 5)
    (hi : p.optimum ≤ I) (hj : I-4.324e-23+1e-7*(θ-phase)^2 ≤ j)
    (hθ : |θ-phase| ≤ 0.021) (c : Rows.Thirteen.Cut → ℝ)
    (hc : Rows.Thirteen.Moved c (fun i => Wide13.location i (Wide13.argument θ)))
    (hu : Rows.Thirteen.Eligible p c (Rows.Thirteen.centers Wide13.cells (Wide13.argument θ))
      (both T 39.65 a b U 39.65 a' b' V))
    (hv : variation p 49.4 (Rows.Thirteen.piecewise Wide13.cells (Wide13.argument θ)
      (fun i => Wide13.location i (Wide13.argument θ)) c)
      (both T 39.65 a b U 39.65 a' b' V) j d e 1.5 3e-12 3e-12) :
    let P := Rows.Thirteen.piecewise Wide13.cells (Wide13.argument θ)
      (fun i => Wide13.location i (Wide13.argument θ)) c
    let W := norm p 49.4 P (both T 39.65 a b U 39.65 a' b' V)
    |θ-phase| < 0.00026 ∧ Real.sqrt (d^2+e^2) < 6.14e-7 ∧ |W| < 9.6e-7 ∧
      Switches.energy d e W < 5.928e-15 := by
  intro P W
  have hh : Costs p 49.4 P (both T 39.65 a b U 39.65 a' b' V)
      j d e 1.5 3e-12 3e-12 (2*wide p) := by
    refine ⟨hv,_,s.both_adm t hT,(s.cost t hT hk).trans ?_⟩
    linarith only [ht.cost p,hs.cost p]
  have hm := wide_input hi hj (Rows.Thirteen.compare_wide hp (θ:=θ)
    (hθ.trans (by norm_num)) hc hu hh)
  apply wide_phase (lt_of_le_of_lt hm ?_)
  linarith only [thirteen hp]
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZAsym
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Parameters Remote
variable {p : Parameters} {T h f g : ℝ → ℝ}
variable {a z b r U l u x w b' θ d e I j : ℝ}

def asym (T : ℝ → ℝ) (z a b U w b' v t x : ℝ) :=
  if 0 ≤ x then half T z a b U x else -past (flipLaw T) w b' v t (-x)

theorem asym_meas (ht : Measurable T) (z a b U w b' v t : ℝ) :
    Measurable (asym T z a b U w b' v t) := by
  apply Measurable.ite (measurableSet_le measurable_const measurable_id) (half_measurable ht ..)
  exact ((half_measurable (ht.comp measurable_neg).neg w v b' t).comp measurable_neg).neg

theorem Strip.past_mem (s : Strip p T h f g w b') (hx : 0 ≤ x) (hn : x ≠ w)
    (hg : f w ≤ g w) :
    past T w b' (f w) (g w) x ∈ Icc (T 0) (g w) := by
  have hw : 0 < w := by linarith only [s.start.1]
  unfold past keptValue
  split
  · split
    · rename_i he
      exact ⟨mono_choice p.Kpos s.policy.opt hx,
        ordered p.Kpos (lt_of_le_of_ne he hn) (s.policy.opt _) s.second⟩
    exact ⟨ordered p.Kpos hw (s.policy.opt _) s.first,hg⟩
  exact ⟨ordered p.Kpos hw (s.policy.opt _) s.second,le_rfl⟩

section
variable (s : Side T h (-l) u (-l) U a 6.8 12.5 11 91 2.02 0 r z b 44)
variable (t : Strip p (flipLaw T) (flipLaw h) f g w b')
variable (ht : Policy p T h) (hg : f w ≤ g w) (hl : g w ≤ l)
include s t hg hl

theorem asym_bound (hx : 0 ≤ x) (hn : x ≠ w) :
    let v := -past (flipLaw T) w b' (f w) (g w) x
    v ∈ Icc (-l) u ∧ 12.5 ≤ U-v := by
  intro v
  have hm := t.past_mem hx hn hg
  have he : 0 < z := s.radius.trans_le s.first
  have hu := s.interval 0 ⟨le_rfl,he⟩
  have hf : flipLaw T 0 = -T 0 := by rw [flipLaw,neg_zero]
  have hv : v ≤ T 0 := by unfold v;linarith only [hf,hm.1]
  exact ⟨⟨neg_le_neg (hm.2.trans hl),hv.trans hu.2⟩,
    (s.earlier 0 s.radius).trans (sub_le_sub_left hv _)⟩

include ht

theorem asym_score (hx : x ∈ Icc (-44:ℝ) 44) (hn : x ≠ r) (hs : x ≠ z) (hw : -x ≠ w) :
    row 0.04 (R (plus h (-l) u U 2.02)) x (asym T z a b U w b' (f w) (g w) x) ≤
      row 0.04 (R h) x (T x) + rightPart a z b r 6.8 12.5 11 U 91 2.02 44 x +
        stripCost w b' (-x) := by
  unfold asym
  split
  · rename_i hm
    exact (s.plus_score ht ⟨hm,hx.2⟩ hn hs).trans (le_add_of_nonneg_right (strip_nn ..))
  rename_i hm
  have he := t.rows (show -x ≤ 44 from by linarith only [hx.1])
  rw [side_risk ht.adm.recv,side_risk ht.adm.recv,show -flipLaw T (-x) = T x by simp [flipLaw],neg_neg] at he
  obtain ⟨hv,hd⟩ := asym_bound s t hg hl (show 0 ≤ -x by linarith only [hm]) hw
  have hr := plus_part ht hv U 2.02
  have hf := false_alarm s.remote s.falseRemote hd
  rw [rightPart_remote (show x ≤ r by linarith only [s.radius,hm]) s.first s.next]
  unfold retainedPart at hr
  unfold row at he ⊢
  linarith only [he,hr,hf]

theorem asym_adm :
    Admissible (p.source.restrict (Icc (-44:ℝ) 44)) (asym T z a b U w b' (f w) (g w))
      (plus h (-l) u U 2.02) := by
  refine bounded_policy (asym_meas ht.adm.sig ..) (plus_meas ht.adm.recv ..) ?_
    (plus_range s.high (s.entry.1.trans s.entry.2) 2.02)
  have hn (v : ℝ) : ∀ᵐ x ∂p.source, x ≠ v := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae (hn z),ae_restrict_of_ae (hn (-w))] with x hx hx'
  unfold asym
  split
  · rename_i hm
    unfold half keptValue
    split
    · split
      · rename_i hz
        have hh := s.interval x ⟨hm,lt_of_le_of_ne hz hx⟩
        exact ⟨hh.1,hh.2.trans s.high⟩
      exact ⟨s.entry.1,s.entry.2.trans s.high⟩
    exact ⟨s.entry.1.trans (s.entry.2.trans s.high),le_rfl⟩
  rename_i hm
  have hh := (asym_bound s t hg hl (show 0 ≤ -x from by linarith only [hm])
    (fun he => hx' (by rw [←he,neg_neg]))).1
  exact ⟨hh.1,hh.2.trans s.high⟩

theorem asym_cost (hs : Bounds a z b r U 34.5 40.18 31.37) (hp : p.σ = 5) :
    J (p.source.restrict (Icc (-44:ℝ) 44)) 0.04 (asym T z a b U w b' (f w) (g w))
      (plus h (-l) u U 2.02) ≤ p.optimum+(strip p+twelve p 34.5 40.18 31.37) := by
  obtain ⟨ha,he⟩ := rightPart_integral p a z b r 6.8 12.5 11 U 91 2.02 44
  refine le_trans (apply_charge ht t.cost (asym_adm s t ht hg hl) ha (strip_int p w b')
    (strip_meas ..) (fun _ => rightPart_nn ..) (strip_nn w b') ?_) ?_
  · have hn (v : ℝ) : ∀ᵐ x ∂p.source, x ≠ v := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (hn r),
      ae_restrict_of_ae (hn z),ae_restrict_of_ae (hn (-w))] with x hx hr hz hw
    exact asym_score s t ht hg hl hx hr hz (fun he => hw (by rw [←he,neg_neg]))
  rw [he]
  have hh := hs.cost s.length p
  unfold total at hh
  linarith only [hh,strip_total hp t.start.1 t.edge t.shift]

theorem stage12_next (hs : Bounds a z b r U 34.5 40.18 31.37) (hp : p.σ = 5)
    (hi : p.optimum ≤ I) (hj : I+1.1e-16+pen θ ≤ j)
    (hθ : |θ-phase| ≤ 0.12) (he : θ ≤ 3.356) (c : Rows.Twelve.Cut → ℝ) (n : Rows.Twelve.Panel)
    (hc : Rows.Twelve.Moved c (Arc.argument θ))
    (hu : Rows.Twelve.Eligible p c (Arc.argument θ) (asym T z a b U w b' (f w) (g w)))
    (hv : variation p 44 (Rows.Twelve.piecewise n c (Arc.argument θ))
      (asym T z a b U w b' (f w) (g w)) j d e 1.35 1e-11 1e-12) :
    let W := norm p 44 (Rows.Twelve.piecewise n c (Arc.argument θ))
      (asym T z a b U w b' (f w) (g w))
    |θ-phase| < 0.021 ∧ Switches.energy d e W < 2.125e-11 := by
  intro W
  have h0 : 0 ≤ θ := by unfold phase at hθ;linarith only [(abs_le.mp hθ).1]
  have hh : Costs p 44 (Rows.Twelve.piecewise n c (Arc.argument θ))
      (asym T z a b U w b' (f w) (g w)) j d e 1.35 1e-11 1e-12 (strip p+twelve p 34.5 40.18 31.37) :=
    ⟨hv,_,asym_adm s t ht hg hl,asym_cost s t ht hg hl hs hp⟩
  have hm := arc_input hi hj (Rows.Twelve.compare_arc hp h0 he hc hu n hh)
  exact (next_phase hθ (lt_of_le_of_lt hm
    ((add_comm _ _).trans_lt (twelve_second hp)))).2
end
end Debit.Fill

end Wits.Gaussian.V14.Outer

end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Fill
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
set_option autoImplicit false
set_option Elab.async false
open Parameters Remote
variable {p : Parameters} {T h f g : ℝ → ℝ}
variable {a z b r U l u a' z' b' r' V w : ℝ}

theorem first_extension (s : Side T h (-l) u (-V) U a 6.8 12.5 11 91 2.02 2.02 r z b 44)
    (t : Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' 6.8 12.5 11 91 2.02 2.02 r' z' b' 44)
    (hs : Bounds a z b r U 34.5 36.08 27.55) (ht : Bounds a' z' b' r' V 31.22 31.89 23.65)
    (hT : Policy p T h) (hk : p.k^2 = 0.04) (hp : p.σ = 5) :
    fittedJ (p.source.restrict (Icc (-44) 44)) 0.04 (both T z a b U z' a' b' V) ≤
      p.optimum+1.064e-9 := by
  refine (finite_refit (restricted p (by norm_num : (0:ℝ)<44))
    (s.both_adm t hT) _).trans ((s.cost t hT hk).trans ?_)
  linarith only [ht.cost t.length p,hs.cost s.length p,twelve_first hp]

theorem second_extension (s : Side T h (-l) u (-l) U a 6.8 12.5 11 91 2.02 0 r z b 44)
    (t : Strip p (flipLaw T) (flipLaw h) f g w b')
    (hT : Policy p T h) (hg : f w ≤ g w) (hl : g w ≤ l)
    (hs : Bounds a z b r U 34.5 40.18 31.37) (hp : p.σ = 5) :
    fittedJ (p.source.restrict (Icc (-44) 44)) 0.04 (asym T z a b U w b' (f w) (g w)) ≤
      p.optimum+2.125e-11 := by
  refine (finite_refit (restricted p (by norm_num : (0:ℝ)<44))
    (asym_adm s t hT hg hl) _).trans ((asym_cost s t hT hg hl hs hp).trans ?_)
  linarith only [twelve_second hp]

theorem wide_extension (s : Side T h (-l) u (-V) U a 7.7 14 10.24 92 2.30 2.30 r 39.65 b 49.4)
    (t : Side (flipLaw T) (flipLaw h) (-u) l (-U) V a' 7.7 14 10.24 92 2.30 2.30 r' 39.65 b' 49.4)
    (hs : Wide a b r U) (ht : Wide a' b' r' V)
    (hT : Policy p T h) (hk : p.k^2 = 0.04) :
    fittedJ (p.source.restrict (Icc (-49.4) 49.4)) 0.04 (both T 39.65 a b U 39.65 a' b' V) ≤
      p.optimum+2*wide p := by
  refine (finite_refit (restricted p (by norm_num : (0:ℝ)<49.4))
    (s.both_adm t hT) _).trans ((s.cost t hT hk).trans ?_)
  linarith only [ht.cost p,hs.cost p]
end Wits.Gaussian.V14.Outer.Debit.Fill
end
