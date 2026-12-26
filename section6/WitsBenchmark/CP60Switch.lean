/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP59TerminalFloor
public import WitsBenchmark.CP59WideExtension_T
public import WitsBenchmark.V14OuterChannel
public import WitsBenchmark.V14OuterE22Receiver
public import WitsBenchmark.V14OuterEdge
public import WitsBenchmark.V14OuterE22Region
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

-- V14OuterE22Opposing.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters Central Rows
variable {p : Parameters} {a c d z : ℝ}

theorem scale_low (hp : p.σ = 5) (ha : a ≤ 32.04) (hc : 40.81 ≤ c) :
    1e-11 ≤ Source.mass p a c := by
  apply le_trans _ (Source.interval_bound hp ha hc)
  rw [massUnit,dens_eq hp,unitsH]
  have hh := Gap.Lift.normal_low
  norm_num at hh ⊢
  linarith only [hh]

theorem A_at : A 1.65 ≤ 1.01 := by
  have he : Real.exp (0.42*1.65) ≤ 3 :=
    le_trans (Real.exp_le_exp.mpr (by norm_num : (0.42:ℝ)*1.65 ≤ 1))
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  rw [A_eq]
  linarith only [he]

theorem elapsed (hd : 7.57 ≤ d) :
    (d+2.48)*lik 1.65 (-d) ≤ 1e-16 := by
  have hm : d+2.48 ≤ 11*Real.exp (d*1.65+d^2/2-41) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num))
    linarith only [hd,pow_le_pow_left₀ (by norm_num) hd 2]
  have he := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-d*1.65-(-d)^2/2)).le
  rw [mul_assoc,←Real.exp_add,show d*1.65+d^2/2-41+(-d*1.65-(-d)^2/2) = -41 by ring] at he
  apply le_trans he
  have hh := exp_floor 82000000 600000000000000000000000000000000 (by decide +kernel)
  rw [show ((82000000:ℤ):ℝ)/2000000 = 41 by norm_num] at hh
  push_cast at hh
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [hh]

theorem hind (hd : 4.2 ≤ d) :
    (1-2.48/4.2)*(d*lik 1.65 d) ≤ (d-2.48)*lik 1.65 d := by
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd]) (Real.exp_pos _).le

theorem decay (hd : 4.2 ≤ d) (hz : z ≤ 1.65) :
    d*lik z d ≤ Real.exp (4.2*(z-1.65))*(d*lik 1.65 d) := by
  unfold lik
  rw [mul_left_comm (Real.exp _),←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by linarith only [hd])
  apply Real.exp_le_exp.mpr
  linarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hz)]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22FarNumbers.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Rows Parameters TableBound
variable {p : Parameters} {z : ℝ}

theorem mass_alpha (hp : p.σ = 5) : 1.6e-16 ≤ Outer.Q p 40.81 := by
  refine le_trans ?_ (measureReal_mono (μ:=p.source) (show Ioc (40.81:ℝ) 49.4 ⊆ Ioi 40.81 from Ioc_subset_Ioi_self))
  apply le_trans _ (Source.suffix_bound hp le_rfl)
  rw [massUnit,dens_eq hp,unitsH]
  have hh := Gap.Lift.normal_low
  norm_num at hh ⊢
  linarith only [hh]

theorem at65 : TableBound.Q 6.5 < 4.2e-11 := by
  have hm := (mills_pair 6.5).1
  have hh : bell 6.5 < 2.71e-10 := by
    have he := exp_floor 42250000 1494000000000000000000000 (by decide +kernel)
    rw [show ((42250000:ℤ):ℝ)/2000000 = 6.5^2/2 by norm_num] at he
    push_cast at he
    rw [show bell 6.5 = unitFactor * W 6.5 0 from normalize 0 _,W,zero_sub,neg_sq,
      neg_div,Real.exp_neg,←div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
    unfold unitFactor
    linarith only [Gap.Lift.normal_high,he]
  linarith only [hh,hm]

theorem at99 : TableBound.Q 9.9 < 2.2e-23 := by
  have hm := (mills_pair 9.9).1
  have hh : bell 9.9 < 2.16e-22 := by
    have he := exp_floor 98010000 1910000000000000000000000000000000000 (by decide +kernel)
    rw [show ((98010000:ℤ):ℝ)/2000000 = 9.9^2/2 by norm_num] at he
    push_cast at he
    rw [show bell 9.9 = unitFactor * W 9.9 0 from normalize 0 _,W,zero_sub,neg_sq,
      neg_div,Real.exp_neg,←div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
    unfold unitFactor
    linarith only [Gap.Lift.normal_high,he]
  linarith only [hh,hm]

theorem far_total (hp : p.σ = 5) :
    220^2*TableBound.Q 6.5 + 16.4^2*TableBound.Q 9.9/Outer.Q p 40.81 < 0.00004 := by
  have hi : 16.4^2*TableBound.Q 9.9/Outer.Q p 40.81 ≤ 0.000037 := by
    rw [div_le_iff₀ (Outer.Q_pos _ _)]
    linarith only [mass_alpha hp,at99]
  linarith only [hi,at65]

theorem far_line (hz : z < -6.5) :
    (147+2*|z|)^2 ≤ 630*(z^2-1) := by
  rw [abs_of_neg (by linarith only [hz])]
  linarith only [sq_nonneg (z+6.5),hz]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22FarCharge.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters TableBound

def leftLine (z : ℝ) := 630*(z^2-1)*gaussianPDFReal 0 1 z

def rightLine (p : Parameters) (z : ℝ) := 16.4^2*gaussianPDFReal (-16.4) 1 z/Outer.Q p 40.81

def farBound (p : Parameters) (z : ℝ) :=
  (Iio (-6.5)).indicator leftLine z+(Ici (-6.5)).indicator (rightLine p) z

theorem left_int : Integrable leftLine := by
  have hi : Integrable (fun x => x^2-1) noise := unit_second.1.sub (integrable_const _)
  apply (Transfer.shift_iff 0 (g:=fun x => 630*(x^2-1)) (by fun_prop)).mp
  simp only [zero_add]
  exact hi.const_mul _

theorem right_int (p : Parameters) : Integrable (rightLine p) :=
  ((integrable_gaussianPDFReal (-16.4) 1).const_mul _).div_const _

theorem far_int (p : Parameters) : Integrable (farBound p) :=
  (left_int.indicator measurableSet_Iio).add ((right_int p).indicator measurableSet_Ici)

theorem left_cost : (∫ z in Iio (-6.5:ℝ), leftLine z) ≤ 220^2*TableBound.Q 6.5 := by
  have he : (∫ z in Iio (-6.5:ℝ), leftLine z) =
      630*(∫ z in Iio (-6.5:ℝ), z^2-1 ∂noise) := by
    rw [←integral_const_mul,←integral_indicator measurableSet_Iio,
      ←integral_indicator measurableSet_Iio,noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
    apply integral_congr_ae
    filter_upwards with z
    simp only [indicator,smul_eq_mul,leftLine]
    split <;> ring
  have hh := Resolution.centered_left (-6.5) 0
  simp only [Resolution.centered,zero_mul,sub_zero,zero_sub,neg_neg,bell_neg] at hh
  rw [he,hh]
  have hn : 0 ≤ TableBound.Q 6.5 := measureReal_nonneg
  linarith only [(mills_pair 6.5).2,hn]

theorem far_cost {p : Parameters} (hp : p.σ = 5) : (∫ z, farBound p z) < 0.00004 := by
  have he := (Resolution.tail_integral (-6.5) (-16.4)).2
  rw [show (-6.5:ℝ)- -16.4=9.9 by norm_num] at he
  unfold farBound
  rw [integral_add (left_int.indicator measurableSet_Iio)
    ((right_int p).indicator measurableSet_Ici),integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ici]
  unfold rightLine
  rw [integral_div,integral_const_mul,he]
  exact lt_of_le_of_lt (add_le_add left_cost le_rfl) (far_total hp)

end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22GoodMass.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters Central
variable {p : Parameters} {T h : ℝ → ℝ} {a : ℝ}

def good (a : ℝ) (T : ℝ → ℝ) := Iic a ∩ {x | |T x| ≤ 8}

theorem inner_mass (hp : p.σ = 5) :
    0.15 < 2*dens p 1 ∧ 2*dens p 1 ≤ p.source.real (Ioc (-1) 1) := by
  constructor
  · rw [dens_eq hp]
    have hm := mul_le_mul (div_le_div_of_nonneg_right Gap.Lift.normal_low.le
      (by norm_num : (0:ℝ) ≤ 5)) (Real.add_one_le_exp (-(1^2)/50))
      (by norm_num) (by positivity)
    linarith only [hm]
  have he : p.source.real (Ioc (-1) 1) = ∫ x in Ioc (-1) 1, dens p x := by
    rw [←show (∫ _ in Ioc (-1) 1, (1:ℝ) ∂p.source) =
        p.source.real (Ioc (-1) 1) by rw [setIntegral_const,smul_eq_mul,mul_one],
      ←integral_indicator measurableSet_Ioc,source,integral_gaussianReal_eq_integral_smul p.Vpos,
      ←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul,indicator,dens]
    split <;> simp
  rw [he]
  refine le_trans (b:=∫ _ in Ioc (-1:ℝ) 1, dens p 1) (le_of_eq ?_) ?_
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc]
    norm_num
  have hi : IntegrableOn (fun _ => dens p 1) (Ioc (-1:ℝ) 1) :=
    (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  apply setIntegral_mono_on hi (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioc
  intro x hx
  change dens p 1 ≤ dens p x
  rw [dens_eq hp,dens_eq hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hh := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hx.1.le,hx.2⟩) 2
  rw [sq_abs] at hh
  linarith only [hh]

theorem good_set (ht : Measurable T) (a : ℝ) : MeasurableSet (good a T) :=
  measurableSet_Iic.inter (measurableSet_le ht.abs measurable_const)

theorem enough_mass (ht : Remote.Policy p T h) (hp : p.σ = 5)
    (hk : p.k^2 = 0.04) (ho : p.optimum ≤ 0.167) (ha : 1 ≤ a) :
    2*dens p 1-0.167/(49*0.04) ≤ p.source.real (good a T) ∧
    0.01 < p.source.real (good a T) := by
  have he : 0.04*(∫ x, (T x-x)^2 ∂p.source) ≤ 0.167 := by
    rw [←ht.best,cost,J,hk] at ho
    apply le_trans _ ho
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  have hh : (∫ _ in Ioc (-1) 1, (49:ℝ) ∂p.source) ≤
      ∫ x, (good a T).indicator (fun _ => 49) x+(T x-x)^2 ∂p.source := by
    rw [←integral_indicator measurableSet_Ioc]
    apply integral_mono ((integrable_const _).indicator measurableSet_Ioc)
      (((integrable_const _).indicator (good_set ht.adm.sig a)).add ht.adm.effort)
    intro x
    rw [Pi.add_apply]
    by_cases hx : x ∈ Ioc (-1:ℝ) 1
    · rw [indicator_of_mem hx]
      by_cases hg : x ∈ good a T
      · rw [indicator_of_mem hg];exact le_add_of_nonneg_right (sq_nonneg _)
      rw [indicator_of_notMem hg,zero_add]
      have hl : 8 < |T x| := lt_of_not_ge fun h => hg ⟨hx.2.trans ha,h⟩
      have hs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le,hx.2⟩
      have hd : 7 ≤ |T x-x| := by linarith only [hl,abs_sub_abs_le_abs_sub (T x) x,hs]
      have hu := pow_le_pow_left₀ (by norm_num) hd 2
      rw [sq_abs] at hu
      exact le_trans (by norm_num) hu
    rw [indicator_of_notMem hx]
    exact add_nonneg (indicator_nonneg (fun _ _ => by norm_num) _) (sq_nonneg _)
  rw [integral_add ((integrable_const _).indicator (good_set ht.adm.sig a)) ht.adm.effort,
    integral_indicator (good_set ht.adm.sig a),setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul] at hh
  constructor <;> linarith only [hh,he,(inner_mass hp).1,(inner_mass hp).2]

end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Likelihood.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {μ x : ℝ}

theorem risk (ht : Remote.Policy p T h)
    (hl : ∀ t ∈ Icc (0:ℝ) 6, previous t-0.0004-adverse t ≤ μ-h (μ-t)) :
    (∫ x in (0:ℝ)..6, lowerRisk x) ≤ R h μ := by
  let f := fun x : ℝ => (μ-h (μ+x))^2
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hc : Continuous h := by rw [ht.fit];exact post_cont _
  have hi : Integrable f ((gaussianReal 0 1).map (fun x => -x)) := by
    rw [Remote.reflect_map]
    exact R_integrable hc (by linarith [p.hs] : 0 ≤ 2*p.σ) ht.recv μ
  have he : R h μ = ∫ x, f (-x) ∂gaussianReal 0 1 :=
    (Remote.reflect_int 1 (show Measurable f by unfold f;fun_prop)).symm
  rw [he]
  refine le_trans ?_ (setIntegral_le_integral (s:=Ioc 0 6) (hi.comp_measurable measurable_neg)
    (.of_forall fun _ => sq_nonneg _))
  rw [intervalIntegral.integral_of_le (by norm_num),←integral_indicator measurableSet_Ioc,
    ←integral_indicator measurableSet_Ioc,integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_mono_of_nonneg ?_ ?_ ?_
  · filter_upwards with z
    apply indicator_nonneg
    intro y _
    exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
  · have hco : Continuous (fun x => gaussianPDFReal 0 1 x * f (-x)) := by
      unfold gaussianPDFReal f
      fun_prop
    refine ((integrable_indicator_iff (s:=Ioc (0:ℝ) 6) measurableSet_Ioc).mpr
      (hco.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).congr ?_
    filter_upwards with z
    simp only [Function.comp_apply,smul_eq_mul,indicator]
    split <;> simp
  filter_upwards with z
  simp only [Function.comp_apply,smul_eq_mul,indicator]
  split
  · rename_i hz
    have hg : gain z ≤ |μ-h (μ-z)| :=
      max_le ((hl z (Ioc_subset_Icc_self hz)).trans (le_abs_self _)) (abs_nonneg _)
    have hh := pow_le_pow_left₀ (show 0 ≤ gain z from le_max_right _ _) hg 2
    rw [sq_abs,sub_eq_add_neg μ z] at hh
    exact mul_le_mul_of_nonneg_left hh (gaussianPDFReal_nonneg ..)
  simp

theorem pairwise {m₁ m₂ t₁ t₂ w : ℝ} (ha : 0 < m₁) (hb : 0 < m₂)
    (hu : t₁ ≤ μ+0.0004) (hl : t₂ ≤ μ-7.57)
    (ho : b x / A x ≤ m₂/m₁) (hw : w ≤ (m₁*t₁ + m₂*t₂)/(m₁+m₂)) :
    previous x - 0.0004 ≤ μ-w := by
  have hg : b x * m₁ ≤ m₂ * A x := (div_le_div_iff₀ (A_pos _) ha).mp ho
  have he := (le_div_iff₀ (add_pos ha hb)).mp hw
  have hf : previous x ≤ 7.57*m₂/(m₁+m₂) := by
    rw [previous,div_le_div_iff₀ (add_pos (A_pos _) (b_pos _)) (add_pos ha hb)]
    linarith only [hg]
  apply le_trans (sub_le_sub_right hf 0.0004)
  rw [sub_le_iff_le_add,div_le_iff₀ (add_pos ha hb)]
  linarith only [he,mul_le_mul_of_nonneg_left hu ha.le,mul_le_mul_of_nonneg_left hl hb.le,hb]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Odds.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters
variable {p : Parameters} {a c x r G : ℝ} {f g : ℝ → ℝ}

theorem branch_ratio (hp : p.σ = 5) (hr : r ≤ 24.17) (ha : 31.90 ≤ a)
    (c : ℝ) : 7000 * Source.mass p a c < Source.mass p r a := by
  have hra : r ≤ a := by linarith only [hr,ha]
  have hh := (lt_div_iff₀ (Q_pos p 31.90)).mp (lt_sub_iff_add_lt.mp (ratio_low hp))
  have ht : Source.mass p r a = Q p r-Q p a := by
    rw [Source.mass,←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi hra) measurableSet_Ioi]
    rfl
  have hu : Q p a ≤ Q p 31.90 := measureReal_mono (Ioi_subset_Ioi ha)
  have hv : Q p 24.17 ≤ Q p r := measureReal_mono (Ioi_subset_Ioi hr)
  have hw : Source.mass p a c ≤ Q p a := measureReal_mono Ioc_subset_Ioi_self
  rw [ht]
  linarith only [hh,hu,hv,hw]

theorem preceding_den (hp : p.σ = 5) (hr : 24.167 ≤ r) (hra : r < a)
    (hg : Branch g r a) (y : ℝ) : 0.9948 < den p g r a y := by
  have h₀ : 0 < r := by linarith only [hr]
  have he := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25) (by norm_num) hr)
    (by norm_num : (0:ℝ) ≤ 0.042)
  have hs : signalVar p g r a < 0.0102 := (fluctuation_var hp h₀ hra hg).trans_lt
    ((pow_le_pow_left₀ (by positivity) he 2).trans_lt (by norm_num))
  linarith only [den_lower p hra hg y,hs]

theorem tilt_lower (hx : x ≤ 6) (hG : G ∈ Icc (7.99:ℝ) 8.153) :
    Real.exp (8.153*(x-8.153/2)) ≤ Real.exp (G*(x-G/2)) := by
  apply Real.exp_le_exp.mpr
  linarith only [mul_nonneg (sub_nonneg.mpr hG.2)
    (show 0 ≤ G+8.153-2*x by linarith only [hG.1,hx])]

def current (p : Parameters) (f : ℝ → ℝ) (a c x : ℝ) :=
  Source.mass p a c * den p f a c (-x)
def prior (p : Parameters) (g : ℝ → ℝ) (r a G x : ℝ) :=
  Source.mass p r a * den p g r a (G-x) * Real.exp (G*(x-G/2))

theorem current_bound (hp : p.σ = 5) (ha : 31.90 ≤ a) (hac : a < c)
    (hf : Branch f a c) (x : ℝ) :
    0.994 * Source.mass p a c ≤ current p f a c x := by
  rw [current,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Source.pos _ hac).le
  linarith only [var_small hp ha hac hf,den_lower p hac hf (-x)]

theorem odds (hp : p.σ = 5) (hr : r ∈ Icc (24.167:ℝ) 24.17) (ha : 31.90 ≤ a)
    (hac : a < c) (hf : Branch f a c) (hg : Branch g r a) (hd : c-a ≤ 10)
    (hx : x ∈ Icc (0:ℝ) 6) (hG : G ∈ Icc (7.99:ℝ) 8.153) :
    0 < current p f a c x ∧ 0 < prior p g r a G x ∧
      b x / A x ≤ prior p g r a G x / current p f a c x := by
  have hra : r < a := by linarith only [hr.2,ha]
  have hm := Source.pos p hac
  have hu := den_upper p hac hf hd (var_small hp ha hac hf).le (-x)
  rw [abs_neg,abs_of_nonneg hx.1] at hu
  have hl := preceding_den hp hr.1 hra hg (G-x)
  have h₁ : 0 < current p f a c x :=
    lt_of_lt_of_le (by positivity) (current_bound hp ha hac hf x)
  have h₂ : 0 < prior p g r a G x := mul_pos
    (mul_pos (Source.pos p hra) (lt_trans (by norm_num) hl)) (Real.exp_pos _)
  refine ⟨h₁,h₂,(div_le_div_iff₀ (A_pos _) h₁).mpr ?_⟩
  have he := mul_le_mul (mul_le_mul (branch_ratio hp hr.2 ha c).le hl.le
    (by norm_num) (Source.pos p hra).le) (tilt_lower hx.2 hG)
    (Real.exp_pos _).le (mul_pos (Source.pos p hra) (lt_trans (by norm_num) hl)).le
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hm.le)
    (b_pos x).le) ?_
  exact le_trans (le_of_eq (by unfold b;ring)) (mul_le_mul_of_nonneg_right he (A_pos x).le)
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22RightNoise.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Rows Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {μ : ℝ}

theorem noise_lower : 0.049 < (gaussianReal 0 1).real (Ioi 1.65) := by
  have h₁ := (area_bound (x:=8250) (a:=5646537783774271150503004)
    (b:=5646537783774271150503008) (by decide +kernel)).2
  have h₂ := (area_bound (x:=17000) (a:=6262347904458019605805527)
    (b:=6262347904458019605805531) (by decide +kernel)).1
  rw [show coord 8250 = 8.25 by norm_num [coord]] at h₁
  rw [show coord 17000 = 17 by norm_num [coord]] at h₂
  unfold scaled unitsH at h₁ h₂
  push_cast at h₁ h₂
  have hm : 0.615 ≤ Harea 17-Harea 8.25 := by linarith only [h₁,h₂]
  have hh : (gaussianReal 0 1).real (Ioc 1.65 3.4) =
      ∫ x in (1.65:ℝ)..3.4, (Real.sqrt (2*Real.pi))⁻¹ * sourceShape (5*x) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      ←show (∫ _ in Ioc 1.65 3.4, (1:ℝ) ∂gaussianReal 0 1) =
        (gaussianReal 0 1).real (Ioc 1.65 3.4) by rw [setIntegral_const,smul_eq_mul,mul_one],
      ←integral_indicator measurableSet_Ioc,integral_gaussianReal_eq_integral_smul one_ne_zero,
      ←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul,indicator,gaussianPDFReal,sourceShape,NNReal.coe_one,sub_zero,mul_one]
    split
    · rw [mul_one];congr 2;ring
    simp
  refine lt_of_lt_of_le (b:=(gaussianReal 0 1).real (Ioc 1.65 3.4)) ?_
    (measureReal_mono Ioc_subset_Ioi_self)
  have hi (a b : ℝ) : IntervalIntegrable sourceShape volume a b :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  rw [hh,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ (by norm_num : (5:ℝ) ≠ 0),smul_eq_mul,
    show (5:ℝ)*1.65 = 8.25 by norm_num,show (5:ℝ)*3.4 = 17 by norm_num,
    show (∫ y in (8.25:ℝ)..17, sourceShape y) = Harea 17-Harea 8.25 by
      unfold Harea;rw [←intervalIntegral.integral_add_adjacent_intervals (hi 0 8.25) (hi 8.25 17)];ring]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul Gap.Lift.normal_low.le
    (mul_le_mul_of_nonneg_left hm (by norm_num)) (by norm_num) (by positivity))

theorem upper_obs (ht : Remote.Policy p T h) (hr : R h μ ≤ 0.30) :
    h (μ+1.65) < μ+2.48 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hm : Monotone h := by rw [ht.fit];exact post_mono _
  have hc : Continuous h := by rw [ht.fit];exact post_cont _
  have hi := R_integrable hc (by linarith [p.hs] : 0 ≤ 2*p.σ) ht.recv μ
  by_contra! hh
  have hh' : (∫ _ in Ioi 1.65, (2.48:ℝ)^2 ∂gaussianReal 0 1) ≤ R h μ := by
    refine le_trans ?_ (setIntegral_le_integral (s:=Ioi 1.65) hi
      (.of_forall fun _ => sq_nonneg _))
    apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioi
    intro x hx
    have h₀ := hm (add_le_add le_rfl (le_of_lt hx) : μ+1.65 ≤ μ+x)
    rw [←neg_sq (μ-h (μ+x))]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [h₀,hh]) 2
  rw [setIntegral_const,smul_eq_mul] at hh'
  linarith only [noise_lower,hh',hr]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Long.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {r a c x y μ : ℝ}

structure Long (p : Parameters) (T h : ℝ → ℝ) (r a c μ : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  policy : Remote.Policy p T h
  scale : p.σ = 5
  cost : p.k^2 = 0.04
  fourth : r ∈ Icc (24.167:ℝ) 24.17
  start : a ∈ Icc (31.90:ℝ) 32.04
  finish : 40.81 ≤ c
  outward : Branch f a c
  inward : Branch g r a
  keep : EqOn T g (Ioo r a)
  full : EqOn T f (Ioo a c)
  mean : intervalMean p f a c = μ
  gap : μ-intervalMean p g r a ∈ Icc (7.99:ℝ) 8.153
  offset : μ-a ∈ Icc (3.819:ℝ) 4.029
  center : ∃ b ∈ Ioo a c, f b = b ∧ c-b ≤ 5.75
  jump : ∀ x > c, 4.2 ≤ T x-f c
  risk : R h μ ≤ 0.30

namespace Long
variable (L : Long p T h r a c μ)
include L

theorem first : r < a := by linarith only [L.fourth.2,L.start.1]
theorem next : a < c := by linarith only [L.start.2,L.finish]

theorem trace : L.f a ≤ μ ∧ μ ≤ L.f c := by
  obtain ⟨y,hy,he⟩ := realizes p L.outward L.next
  rw [L.mean] at he
  constructor
  · linarith only [(L.outward.difference (x:=a) le_rfl hy.2 hy.1).1,he]
  linarith only [(L.outward.difference hy.1 le_rfl hy.2).1,he]

theorem length : c-a ≤ 10 := by
  obtain ⟨y,hy,he,hd⟩ := L.center
  have hh := (L.outward.difference (x:=a) le_rfl hy.2.le hy.1.le).2
  linarith only [hh,L.trace.1,L.offset.2,he,hd]

theorem above (hx : c < x) : 4.2 ≤ T x-μ := by
  linarith only [L.jump x hx,L.trace.2]

theorem below (hx : x < a) : 7.57 ≤ μ-T x := by
  have ho := (Gap.traces L.policy L.first L.inward L.keep).2 a ⟨L.first.le,le_rfl⟩
  have hh := ordered p.Kpos hx (L.policy.opt x) ho
  have hv := fluctuation_bound p L.first L.inward
    (by linarith only [L.fourth.1,L.start.2]) (show a ∈ Icc r a from ⟨L.first.le,le_rfl⟩)
  unfold fluctuation at hv
  linarith only [hh,(abs_le.mp hv).2,L.gap.1]

theorem far (hx : x < a) : 16.4 ≤ (μ+8.87)-T x := by
  linarith only [L.below hx]

theorem obs : h (μ+1.65) ≤ μ+2.48 := (upper_obs L.policy L.risk).le

theorem μlow : 31.90+3.819 ≤ μ := by linarith only [L.offset.1,L.start.1]

end Long
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22LateHi00.lean
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsHi00 : List Piece := [
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 2⟩,
  ⟨160, 2⟩,
  ⟨160, 3⟩,
  ⟨160, 3⟩,
  ⟨160, 4⟩,
  ⟨160, 6⟩,
  ⟨160, 8⟩,
  ⟨160, 10⟩,
  ⟨160, 14⟩,
  ⟨160, 18⟩,
  ⟨160, 24⟩,
  ⟨160, 33⟩,
  ⟨160, 44⟩,
  ⟨160, 59⟩,
  ⟨160, 79⟩,
  ⟨160, 105⟩,
  ⟨160, 140⟩,
  ⟨160, 187⟩,
  ⟨160, 249⟩,
  ⟨160, 331⟩,
  ⟨160, 440⟩,
  ⟨160, 583⟩,
  ⟨160, 771⟩,
  ⟨160, 1019⟩,
  ⟨160, 1345⟩,
  ⟨160, 1771⟩,
  ⟨160, 2329⟩,
  ⟨160, 3058⟩,
  ⟨160, 4010⟩,
  ⟨160, 5248⟩,
  ⟨160, 6858⟩,
  ⟨160, 8948⟩,
  ⟨160, 11656⟩,
  ⟨160, 15159⟩,
  ⟨160, 19683⟩,
  ⟨160, 25518⟩,
  ⟨160, 33028⟩,
  ⟨160, 42681⟩,
  ⟨160, 55067⟩,
  ⟨160, 70934⟩,
  ⟨160, 91227⟩,
  ⟨160, 117138⟩,
  ⟨160, 150167⟩,
  ⟨160, 192203⟩,
  ⟨160, 245611⟩,
  ⟨160, 313359⟩,
  ⟨160, 399154⟩,
  ⟨160, 507627⟩,
  ⟨160, 644546⟩,
  ⟨160, 817087⟩,
  ⟨160, 1034161⟩,
  ⟨160, 1306811⟩,
  ⟨160, 1648705⟩,
  ⟨160, 2076720⟩,
  ⟨160, 2611668⟩,
  ⟨160, 3279166⟩,
  ⟨160, 4110681⟩,
  ⟨160, 5144810⟩,
  ⟨160, 6428803⟩,
  ⟨160, 8020399⟩,
  ⟨160, 9990033⟩,
  ⟨160, 12423473⟩,
  ⟨160, 15424968⟩,
  ⟨160, 19121002⟩,
  ⟨160, 23664762⟩,
  ⟨160, 29241441⟩,
  ⟨160, 36074518⟩,
  ⟨160, 44433184⟩,
  ⟨160, 54641104⟩,
  ⟨160, 67086730⟩,
  ⟨160, 82235420⟩,
  ⟨160, 100643638⟩,
  ⟨160, 122975580⟩,
  ⟨160, 150022553⟩,
  ⟨160, 182725584⟩,
  ⟨160, 222201659⟩,
  ⟨160, 269774168⟩,
  ⟨160, 327008130⟩,
  ⟨160, 395750868⟩,
  ⟨160, 478178799⟩,
  ⟨160, 576851324⟩,
  ⟨160, 694772445⟩,
  ⟨160, 835461407⟩,
  ⟨160, 1003033218⟩,
  ⟨160, 1202290304⟩,
  ⟨80, 1315514701⟩,
  ⟨80, 1438826358⟩,
  ⟨80, 1573067406⟩,
  ⟨80, 1719145167⟩,
  ⟨80, 1878036495⟩,
  ⟨80, 2050792688⟩,
  ⟨80, 2238544573⟩,
  ⟨80, 2442507867⟩,
  ⟨80, 2663989081⟩,
  ⟨80, 2904391418⟩,
  ⟨80, 3165221152⟩,
  ⟨80, 3448094696⟩,
  ⟨80, 3754745449⟩,
  ⟨80, 4087031586⟩,
  ⟨80, 4446943793⟩,
  ⟨80, 4836613912⟩,
  ⟨80, 5258323562⟩,
  ⟨80, 5714513309⟩,
  ⟨40, 5956335517⟩,
  ⟨40, 6207779867⟩,
  ⟨40, 6469190635⟩,
  ⟨40, 6740933916⟩,
  ⟨40, 7023388079⟩,
  ⟨40, 7316943717⟩,
  ⟨40, 7622004821⟩,
  ⟨40, 7938988318⟩,
  ⟨40, 8268324872⟩,
  ⟨40, 8610459423⟩,
  ⟨40, 8965850656⟩,
  ⟨40, 9334973086⟩,
  ⟨40, 9718315821⟩,
  ⟨40, 10116383521⟩,
  ⟨40, 10529697472⟩,
  ⟨40, 10958795152⟩,
  ⟨40, 11404230949⟩,
  ⟨40, 11866576709⟩,
  ⟨40, 12346422066⟩,
  ⟨40, 12844374947⟩,
  ⟨40, 13361062490⟩,
  ⟨40, 13897130280⟩,
  ⟨40, 14453244341⟩,
  ⟨40, 15030090178⟩,
  ⟨40, 15628374374⟩,
  ⟨40, 16248824676⟩,
  ⟨40, 16892190222⟩,
  ⟨40, 17559242622⟩,
  ⟨40, 18250775699⟩,
  ⟨40, 18967606178⟩,
  ⟨40, 19710574568⟩,
  ⟨40, 20480545946⟩,
  ⟨40, 21278408195⟩,
  ⟨40, 22105075883⟩,
  ⟨40, 22961487974⟩,
  ⟨40, 23848608844⟩,
  ⟨40, 24767429964⟩,
  ⟨40, 25718968616⟩,
  ⟨20, 26206588200⟩,
  ⟨20, 26703476353⟩,
  ⟨20, 27209068812⟩,
  ⟨20, 27723502175⟩,
  ⟨20, 28246914412⟩,
  ⟨20, 28779445047⟩,
  ⟨20, 29321235658⟩,
  ⟨20, 29872428759⟩,
  ⟨20, 30433169678⟩,
  ⟨20, 31003604821⟩,
  ⟨20, 31583882956⟩,
  ⟨20, 32174152801⟩,
  ⟨20, 32774566950⟩,
  ⟨20, 33385278471⟩,
  ⟨20, 34006442415⟩]

theorem checkHi00 : tested true (-35480) (-14780) 35358640279920 cellsHi00 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateHi01.lean
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsHi01 : List Piece := [
  ⟨20, 34638215624⟩,
  ⟨20, 35280755727⟩,
  ⟨20, 35934224279⟩,
  ⟨20, 36598781173⟩,
  ⟨20, 37274591316⟩,
  ⟨20, 37961819987⟩,
  ⟨20, 38660632001⟩,
  ⟨20, 39371196588⟩,
  ⟨20, 40093682800⟩,
  ⟨20, 40828262904⟩,
  ⟨20, 41575109121⟩,
  ⟨20, 42334394102⟩,
  ⟨20, 43106296018⟩,
  ⟨20, 43890989442⟩,
  ⟨20, 44688653318⟩,
  ⟨20, 45499467457⟩,
  ⟨20, 46323611773⟩,
  ⟨20, 47161267980⟩,
  ⟨20, 48012618967⟩,
  ⟨20, 48877849179⟩,
  ⟨20, 49757141882⟩,
  ⟨20, 50650684322⟩,
  ⟨20, 51558660573⟩,
  ⟨20, 52481258020⟩,
  ⟨20, 53418664769⟩,
  ⟨20, 54371068306⟩,
  ⟨20, 55338655063⟩,
  ⟨20, 56321615129⟩,
  ⟨20, 57320135056⟩,
  ⟨20, 58334402872⟩,
  ⟨20, 59364606628⟩,
  ⟨20, 60410932640⟩,
  ⟨20, 61473567660⟩,
  ⟨20, 62552696284⟩,
  ⟨20, 63648503985⟩,
  ⟨20, 64761172824⟩,
  ⟨20, 65890883327⟩,
  ⟨20, 67037816144⟩,
  ⟨20, 68202147506⟩,
  ⟨20, 69384052997⟩,
  ⟨20, 70583705700⟩,
  ⟨20, 71801271931⟩,
  ⟨20, 73036918223⟩,
  ⟨20, 74290808391⟩,
  ⟨20, 75563098700⟩,
  ⟨20, 76853940479⟩,
  ⟨20, 78163485366⟩,
  ⟨20, 79491872741⟩,
  ⟨20, 80839240172⟩,
  ⟨20, 82205717273⟩,
  ⟨20, 83591427891⟩,
  ⟨20, 84996487129⟩,
  ⟨20, 86421001481⟩,
  ⟨20, 87865066665⟩,
  ⟨20, 89328775399⟩,
  ⟨20, 90812202910⟩,
  ⟨20, 92315417820⟩,
  ⟨20, 93838473687⟩,
  ⟨20, 95381413773⟩,
  ⟨20, 96944267204⟩,
  ⟨20, 98527044773⟩,
  ⟨20, 100129751402⟩,
  ⟨20, 101752366449⟩,
  ⟨20, 103394852038⟩,
  ⟨20, 105057157203⟩,
  ⟨20, 106739209609⟩,
  ⟨20, 108440910028⟩,
  ⟨10, 109241514394⟩,
  ⟨10, 110102830245⟩,
  ⟨10, 110968971990⟩,
  ⟨10, 111839865117⟩,
  ⟨10, 112715539051⟩,
  ⟨10, 113595914118⟩,
  ⟨10, 114481023175⟩,
  ⟨10, 115370778866⟩,
  ⟨10, 116265208942⟩,
  ⟨10, 117164223243⟩,
  ⟨10, 118067846984⟩,
  ⟨10, 118975986920⟩,
  ⟨10, 119888662940⟩,
  ⟨10, 120805773852⟩,
  ⟨10, 121727341301⟩,
  ⟨10, 122653258144⟩,
  ⟨10, 123583540185⟩,
  ⟨10, 124518075680⟩,
  ⟨10, 125456879874⟩,
  ⟨10, 126399830339⟩,
  ⟨10, 127346938881⟩,
  ⟨10, 128298082124⟩,
  ⟨10, 129253262684⟩,
  ⟨10, 130212351072⟩,
  ⟨10, 131175346217⟩,
  ⟨10, 132142116971⟩,
  ⟨10, 133112653993⟩,
  ⟨10, 134086815616⟩,
  ⟨10, 135064591787⟩,
  ⟨10, 136045833059⟩,
  ⟨10, 137030523016⟩,
  ⟨10, 138018508991⟩,
  ⟨10, 139009768175⟩,
  ⟨10, 140004132166⟩,
  ⟨10, 141001582707⟩,
  ⟨10, 142001939413⟩,
  ⟨10, 143005177830⟩,
  ⟨10, 144011111863⟩,
  ⟨10, 145019705010⟩,
  ⟨10, 146030770451⟩,
  ⟨10, 147044261359⟩,
  ⟨10, 148059984958⟩,
  ⟨10, 149077882745⟩,
  ⟨10, 150097751721⟩,
  ⟨10, 151119536064⟩,
  ⟨10, 152143020084⟩,
  ⟨10, 153168134159⟩,
  ⟨10, 154194656432⟩,
  ⟨10, 155222513622⟩,
  ⟨10, 156251470579⟩,
  ⟨10, 157281450280⟩,
  ⟨10, 158312202995⟩,
  ⟨10, 159343643292⟩,
  ⟨10, 160375515950⟩,
  ⟨10, 161407726554⟩,
  ⟨10, 162440006797⟩,
  ⟨10, 163472253104⟩,
  ⟨10, 164504189995⟩,
  ⟨10, 165535701255⟩,
  ⟨10, 166566505333⟩,
  ⟨10, 167596478240⟩,
  ⟨10, 168625324221⟩,
  ⟨10, 169652906183⟩,
  ⟨10, 170678921902⟩,
  ⟨10, 171703232070⟩,
  ⟨10, 172725512321⟩,
  ⟨10, 173745613715⟩,
  ⟨10, 174763212155⟩,
  ⟨10, 175778140755⟩,
  ⟨10, 176790063445⟩,
  ⟨10, 177798809126⟩,
  ⟨10, 178804029793⟩,
  ⟨10, 179805541930⟩,
  ⟨10, 180802983204⟩,
  ⟨10, 181796172854⟩,
  ⟨10, 182784730891⟩,
  ⟨10, 183768461382⟩,
  ⟨10, 184746981550⟩,
  ⟨10, 185720084409⟩,
  ⟨10, 186687371296⟩,
  ⟨10, 187648632282⟩,
  ⟨10, 188603458452⟩,
  ⟨10, 189551633181⟩,
  ⟨10, 190492733621⟩,
  ⟨10, 191426526688⟩,
  ⟨10, 192352595565⟩,
  ⟨10, 193270690300⟩,
  ⟨10, 194180385320⟩,
  ⟨10, 195081424811⟩,
  ⟨10, 195973376625⟩,
  ⟨10, 196855973793⟩,
  ⟨10, 197728773220⟩,
  ⟨10, 198591514965⟩,
  ⟨10, 199443733194⟩,
  ⟨10, 200285165588⟩,
  ⟨10, 201115346166⟩,
  ⟨10, 201934008820⟩,
  ⟨10, 202740673210⟩,
  ⟨10, 203535066643⟩,
  ⟨10, 204316714786⟩,
  ⟨10, 205085339061⟩,
  ⟨10, 205840456823⟩,
  ⟨10, 206581791140⟩,
  ⟨10, 207308849080⟩,
  ⟨10, 208021363894⟩,
  ⟨10, 208718834274⟩,
  ⟨10, 209400988148⟩,
  ⟨10, 210067339206⟩,
  ⟨10, 210717603107⟩,
  ⟨10, 211351296605⟩,
  ⟨10, 211968141879⟩,
  ⟨10, 212567654757⟩,
  ⟨10, 213149563757⟩]

theorem checkHi01 : tested true (-14780) (-12310) 272095088454270 cellsHi01 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateHi02.lean
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsHi02 : List Piece := [
  ⟨10, 213713388154⟩,
  ⟨10, 214258860438⟩,
  ⟨10, 214785503133⟩,
  ⟨10, 215293059145⟩,
  ⟨10, 215781055631⟩,
  ⟨10, 216249246319⟩,
  ⟨10, 216697171830⟩,
  ⟨10, 217124580157⟩,
  ⟨10, 217531032203⟩,
  ⟨10, 217916289493⟩,
  ⟨10, 218279920710⟩,
  ⟨10, 218621707755⟩,
  ⟨10, 218941221342⟩,
  ⟨10, 219238266314⟩,
  ⟨10, 219512429682⟩,
  ⟨10, 219763523748⟩,
  ⟨10, 219991160029⟩,
  ⟨10, 220195174203⟩,
  ⟨10, 220375188863⟩,
  ⟨10, 220531055918⟩,
  ⟨10, 220662425762⟩,
  ⟨10, 220769174265⟩,
  ⟨10, 220850964597⟩,
  ⟨10, 220907703526⟩,
  ⟨10, 220939071923⟩,
  ⟨10, 220945006719⟩,
  ⟨10, 220925213426⟩,
  ⟨10, 220879650880⟩,
  ⟨10, 220808051664⟩,
  ⟨10, 220710401654⟩,
  ⟨10, 220586471637⟩,
  ⟨10, 220436262340⟩,
  ⟨10, 220259577445⟩,
  ⟨10, 220056449323⟩,
  ⟨10, 219826708882⟩,
  ⟨10, 219570421003⟩,
  ⟨10, 219287450838⟩,
  ⟨10, 218977886239⟩,
  ⟨10, 218641630247⟩,
  ⟨10, 218278806167⟩,
  ⟨10, 217889333606⟩,
  ⟨10, 217473380541⟩,
  ⟨10, 217030899682⟩,
  ⟨10, 216562087689⟩,
  ⟨10, 216066929239⟩,
  ⟨10, 215545648675⟩,
  ⟨10, 214998278587⟩,
  ⟨10, 214425065056⟩,
  ⟨10, 213826067710⟩,
  ⟨10, 213201575933⟩,
  ⟨10, 212551674248⟩,
  ⟨10, 211876682830⟩,
  ⟨10, 211176726520⟩,
  ⟨10, 210452149485⟩,
  ⟨10, 209703102989⟩,
  ⟨10, 208929964041⟩,
  ⟨10, 208132919198⟩,
  ⟨5, 206549321185⟩,
  ⟨5, 206132154386⟩,
  ⟨5, 205709251259⟩,
  ⟨5, 205280551650⟩,
  ⟨5, 204846300898⟩,
  ⟨5, 204406337080⟩,
  ⟨5, 203960809333⟩,
  ⟨5, 203509754601⟩,
  ⟨5, 203053229726⟩,
  ⟨5, 202591268096⟩,
  ⟨5, 202123926288⟩,
  ⟨5, 201651145402⟩,
  ⟨5, 201173178380⟩,
  ⟨5, 200689870369⟩,
  ⟨5, 200201377254⟩,
  ⟨5, 199707740578⟩,
  ⟨5, 199209015995⟩,
  ⟨5, 198705261213⟩,
  ⟨5, 198196520246⟩,
  ⟨5, 197682745525⟩,
  ⟨5, 197164195026⟩,
  ⟨5, 196640724067⟩,
  ⟨5, 196112487916⟩,
  ⟨5, 195579534098⟩,
  ⟨5, 195041925708⟩,
  ⟨5, 194499719040⟩,
  ⟨5, 193952971436⟩,
  ⟨5, 193401633462⟩,
  ⟨5, 192845970007⟩,
  ⟨5, 192285838788⟩,
  ⟨5, 191721397245⟩,
  ⟨5, 191152706933⟩,
  ⟨5, 190579822479⟩,
  ⟨5, 190002806573⟩,
  ⟨5, 189421720939⟩,
  ⟨5, 188836533354⟩,
  ⟨5, 188247490559⟩,
  ⟨5, 187654462229⟩,
  ⟨5, 187057614792⟩,
  ⟨5, 186457001307⟩,
  ⟨5, 185852688006⟩,
  ⟨5, 185244735749⟩,
  ⟨5, 184633213380⟩,
  ⟨5, 184018085274⟩,
  ⟨5, 183399604657⟩,
  ⟨5, 182777641315⟩,
  ⟨5, 182152363635⟩,
  ⟨5, 181523828207⟩,
  ⟨5, 180892100100⟩,
  ⟨5, 180257244137⟩,
  ⟨5, 179619328382⟩,
  ⟨5, 178978318938⟩,
  ⟨10, 178979835591⟩,
  ⟨10, 177678232832⟩,
  ⟨10, 176365637838⟩,
  ⟨10, 175042485538⟩,
  ⟨10, 173709386924⟩,
  ⟨10, 172366770404⟩,
  ⟨10, 171015245321⟩,
  ⟨10, 169655242231⟩,
  ⟨10, 168287358879⟩,
  ⟨10, 166912029452⟩,
  ⟨10, 165529845110⟩,
  ⟨10, 164141228678⟩,
  ⟨10, 162746764615⟩,
  ⟨10, 161346874286⟩,
  ⟨10, 159942128967⟩,
  ⟨10, 158532941780⟩,
  ⟨10, 157119869809⟩,
  ⟨10, 155703316330⟩,
  ⟨10, 154283834117⟩,
  ⟨10, 152861810745⟩,
  ⟨10, 151437781026⟩,
  ⟨10, 150012120215⟩,
  ⟨10, 148585353734⟩,
  ⟨10, 147157844214⟩,
  ⟨10, 145730094435⟩,
  ⟨10, 144302455905⟩,
  ⟨10, 142875415252⟩,
  ⟨10, 141449307809⟩,
  ⟨10, 140024603921⟩,
  ⟨10, 138601623037⟩,
  ⟨10, 137180817127⟩,
  ⟨10, 135762489333⟩,
  ⟨10, 134347071930⟩,
  ⟨10, 132934855906⟩,
  ⟨10, 131526247937⟩,
  ⟨10, 130121521664⟩,
  ⟨10, 128721075533⟩,
  ⟨10, 127325156785⟩,
  ⟨10, 125934140331⟩,
  ⟨10, 124548265223⟩,
  ⟨10, 123167885029⟩,
  ⟨10, 121793221186⟩,
  ⟨10, 120424606963⟩,
  ⟨10, 119062241779⟩,
  ⟨10, 117706446785⟩,
  ⟨10, 116357404439⟩,
  ⟨10, 115015411625⟩,
  ⟨10, 113680633558⟩,
  ⟨10, 112353355254⟩,
  ⟨10, 111033722332⟩,
  ⟨10, 109721995419⟩,
  ⟨10, 108418313637⟩,
  ⟨10, 107122913799⟩,
  ⟨10, 105835920157⟩,
  ⟨10, 104557549111⟩,
  ⟨10, 103287913663⟩,
  ⟨10, 102027214570⟩,
  ⟨10, 100775545291⟩,
  ⟨10, 99533090892⟩,
  ⟨10, 98299933202⟩,
  ⟨10, 97076237253⟩,
  ⟨10, 95862073442⟩,
  ⟨10, 94657593177⟩,
  ⟨10, 93462851230⟩,
  ⟨10, 92277983806⟩,
  ⟨10, 91103032598⟩,
  ⟨10, 89938120896⟩,
  ⟨10, 88783278962⟩,
  ⟨10, 87638615889⟩,
  ⟨10, 86504149688⟩,
  ⟨10, 85379975510⟩]

theorem checkHi02 : tested true (-12310) (-10770) 267193126951400 cellsHi02 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateHi03.lean
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsHi03 : List Piece := [
  ⟨10, 84266101917⟩,
  ⟨10, 83162614078⟩,
  ⟨10, 82069506671⟩,
  ⟨10, 80986853191⟩,
  ⟨10, 79914640213⟩,
  ⟨10, 78852929625⟩,
  ⟨10, 77801698924⟩,
  ⟨10, 76761000515⟩,
  ⟨10, 75730800010⟩,
  ⟨10, 74711144589⟩,
  ⟨10, 73701989192⟩,
  ⟨10, 72703371031⟩,
  ⟨10, 71715239675⟩,
  ⟨10, 70737621149⟩,
  ⟨10, 69770462475⟩,
  ⟨10, 68813778764⟩,
  ⟨10, 67867509540⟩,
  ⟨10, 66931661906⟩,
  ⟨10, 66006173698⟩,
  ⟨10, 65091043245⟩,
  ⟨10, 64186200262⟩,
  ⟨10, 63291640574⟩,
  ⟨10, 62407287335⟩,
  ⟨10, 61533127665⟩,
  ⟨10, 60669084907⟩,
  ⟨10, 59815138665⟩,
  ⟨10, 58971206767⟩,
  ⟨10, 58137265162⟩,
  ⟨10, 57313230210⟩,
  ⟨10, 56499070102⟩,
  ⟨10, 55694697396⟩,
  ⟨10, 54900080164⟩,
  ⟨10, 54115124773⟩,
  ⟨10, 53339795604⟩,
  ⟨10, 52573998077⟩,
  ⟨10, 51817690876⟩,
  ⟨10, 51070779854⟩,
  ⟨10, 50333220233⟩,
  ⟨10, 49604913306⟩,
  ⟨10, 48885814420⟩,
  ⟨10, 48175824102⟩,
  ⟨10, 47474890484⟩,
  ⟨10, 46782916151⟩,
  ⟨10, 46099848142⟩,
  ⟨10, 45425586446⟩,
  ⟨10, 44760075887⟩,
  ⟨10, 44103216150⟩,
  ⟨10, 43454950626⟩,
  ⟨10, 42815178170⟩,
  ⟨10, 42183840415⟩,
  ⟨10, 41560837295⟩,
  ⟨10, 40946108151⟩,
  ⟨10, 40339551755⟩,
  ⟨10, 39741109447⟩,
  ⟨10, 39150677993⟩,
  ⟨10, 38568197182⟩,
  ⟨10, 37993565100⟩,
  ⟨10, 37426720910⟩,
  ⟨10, 36867563839⟩,
  ⟨10, 36316031818⟩,
  ⟨10, 35772024462⟩,
  ⟨10, 35235479266⟩,
  ⟨10, 34706296954⟩,
  ⟨20, 34404613765⟩,
  ⟨20, 33375398761⟩,
  ⟨20, 32374588903⟩,
  ⟨20, 31401541004⟩,
  ⟨20, 30455616617⟩,
  ⟨20, 29536183974⟩,
  ⟨20, 28642617052⟩,
  ⟨20, 27774296814⟩,
  ⟨20, 26930612265⟩,
  ⟨20, 26110961223⟩,
  ⟨20, 25314748926⟩,
  ⟨20, 24541389181⟩,
  ⟨20, 23790306957⟩,
  ⟨20, 23060934165⟩,
  ⟨20, 22352714076⟩,
  ⟨20, 21665099044⟩,
  ⟨20, 20997552014⟩,
  ⟨20, 20349545693⟩,
  ⟨20, 19720562734⟩,
  ⟨20, 19110096277⟩,
  ⟨20, 18517649812⟩,
  ⟨20, 17942737537⟩,
  ⟨20, 17384883639⟩,
  ⟨20, 16843622468⟩,
  ⟨20, 16318498807⟩,
  ⟨20, 15809067583⟩,
  ⟨20, 15314894105⟩,
  ⟨20, 14835552993⟩,
  ⟨20, 14370630295⟩,
  ⟨20, 13919720095⟩,
  ⟨20, 13482427648⟩,
  ⟨20, 13058366733⟩,
  ⟨20, 12647161565⟩,
  ⟨20, 12248445340⟩,
  ⟨20, 11861859992⟩,
  ⟨20, 11487056906⟩,
  ⟨20, 11123696681⟩,
  ⟨20, 10771448265⟩,
  ⟨20, 10429988944⟩,
  ⟨20, 10099004828⟩,
  ⟨20, 9778190330⟩,
  ⟨20, 9467247963⟩,
  ⟨20, 9165887498⟩,
  ⟨20, 8873827466⟩,
  ⟨20, 8590793504⟩,
  ⟨40, 8414561909⟩,
  ⟨40, 7884701810⟩,
  ⟨40, 7387280992⟩,
  ⟨40, 6920389558⟩,
  ⟨40, 6482222701⟩,
  ⟨40, 6071075619⟩,
  ⟨40, 5685339543⟩,
  ⟨40, 5323495807⟩,
  ⟨40, 4984112237⟩,
  ⟨40, 4665838345⟩,
  ⟨40, 4367400951⟩,
  ⟨40, 4087600434⟩,
  ⟨40, 3825306644⟩,
  ⟨40, 3579455182⟩,
  ⟨40, 3349043825⟩,
  ⟨40, 3133129274⟩,
  ⟨40, 2930823655⟩,
  ⟨40, 2741291657⟩,
  ⟨40, 2563747536⟩,
  ⟨40, 2397452215⟩,
  ⟨40, 2241710755⟩,
  ⟨40, 2095869878⟩,
  ⟨80, 2001304099⟩,
  ⟨80, 1748132860⟩,
  ⟨80, 1526366786⟩,
  ⟨80, 1332194164⟩,
  ⟨80, 1162254259⟩,
  ⟨80, 1013585725⟩,
  ⟨80, 883580579⟩,
  ⟨80, 769943189⟩,
  ⟨80, 670653958⟩,
  ⟨80, 583936936⟩,
  ⟨80, 508231249⟩,
  ⟨160, 459195689⟩,
  ⟨160, 346888315⟩,
  ⟨160, 261635593⟩,
  ⟨160, 197024544⟩,
  ⟨160, 148136124⟩,
  ⟨160, 111203734⟩,
  ⟨160, 83348158⟩,
  ⟨160, 62372230⟩,
  ⟨160, 46602101⟩,
  ⟨160, 34764739⟩,
  ⟨160, 25893570⟩,
  ⟨160, 19255936⟩,
  ⟨160, 14297408⟩,
  ⟨160, 10599127⟩,
  ⟨160, 7845187⟩,
  ⟨160, 5797717⟩,
  ⟨160, 4277909⟩,
  ⟨160, 3151570⟩,
  ⟨160, 2318161⟩,
  ⟨160, 1702478⟩,
  ⟨160, 1248363⟩,
  ⟨160, 913949⟩,
  ⟨160, 668075⟩,
  ⟨160, 487585⟩,
  ⟨160, 355302⟩,
  ⟨160, 258505⟩,
  ⟨160, 187785⟩,
  ⟨160, 136200⟩,
  ⟨160, 98632⟩,
  ⟨160, 71315⟩,
  ⟨160, 51483⟩,
  ⟨160, 37109⟩,
  ⟨160, 26706⟩,
  ⟨160, 19190⟩,
  ⟨160, 13768⟩,
  ⟨160, 9862⟩,
  ⟨160, 7054⟩,
  ⟨160, 5037⟩,
  ⟨160, 3591⟩]

theorem checkHi03 : tested true (-10770) (-1240) 57829035077450 cellsHi03 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateHi04.lean
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsHi04 : List Piece := [
  ⟨160, 2557⟩,
  ⟨160, 1817⟩,
  ⟨160, 1290⟩,
  ⟨160, 914⟩,
  ⟨160, 647⟩,
  ⟨160, 457⟩,
  ⟨160, 323⟩,
  ⟨160, 227⟩,
  ⟨160, 160⟩,
  ⟨160, 113⟩,
  ⟨160, 79⟩,
  ⟨160, 56⟩,
  ⟨160, 39⟩,
  ⟨160, 28⟩,
  ⟨160, 19⟩,
  ⟨160, 14⟩,
  ⟨160, 10⟩,
  ⟨160, 7⟩,
  ⟨160, 5⟩,
  ⟨160, 4⟩,
  ⟨160, 3⟩,
  ⟨160, 2⟩,
  ⟨160, 2⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩]

theorem checkHi04 : tested true (-1240) 27560 1428800 cellsHi04 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateHi05.lean
section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxRecDepth 22000
set_option maxHeartbeats 9500000

def cellsHi05 : List Piece := [
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨160, 1⟩,
  ⟨120, 1⟩]

theorem checkHi05 : tested true 27560 32000 4440 cellsHi05 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Late

end

-- V14OuterE22LateHiResult.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

theorem upper_integral {p : Parameters} (hp : p.σ = 5) :
    (∫ x in (-8.87:ℝ)..8, upperRisk p x) < 0.15813448 := by
  have p0 := certified hp (by decide) checkHi00
  have p1 := certified hp (by decide) checkHi01
  have s1 := join p true (-35480) (-14780) (-12310) 35358640279920 272095088454270 307453728734190 (by decide) p0 p1
  have p2 := certified hp (by decide) checkHi02
  have s2 := join p true (-35480) (-12310) (-10770) 307453728734190 267193126951400 574646855685590 (by decide) s1 p2
  have p3 := certified hp (by decide) checkHi03
  have s3 := join p true (-35480) (-10770) (-1240) 574646855685590 57829035077450 632475890763040 (by decide) s2 p3
  have p4 := certified hp (by decide) checkHi04
  have s4 := join p true (-35480) (-1240) 27560 632475890763040 1428800 632475892191840 (by decide) s3 p4
  have p5 := certified hp (by decide) checkHi05
  have s5 := join p true (-35480) 27560 32000 632475892191840 4440 632475892196280 (by decide) s4 p5
  have h := s5
  rw [interval,show pt (-35480) = -8.87 by norm_num [pt],show pt 32000 = 8 by norm_num [pt]] at h
  change (∫ x in (-8.87:ℝ)..8, upperRisk p x) ≤ _ / _ at h
  push_cast at h
  linarith only [h]

end Wits.Gaussian.V14.Outer.Debit.Late

end
end

-- V14OuterE22Replacement.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Source
variable {p : Parameters} {a b x μ : ℝ}

theorem suffix_squared (p : Parameters) (a y : ℝ) :
    (∫ x in Ioi a, (y-x)^2 ∂p.source) / Q p a =
      (y-a-Source.excess p a)^2+spread p a := by
  let d := y-a-Source.excess p a
  let F := fun x => x-a-Source.excess p a
  have hi := Source.integrable p a
  have hf : MemLp F 2 p.source := hi.sub (memLp_const _)
  have hh := hf.integrable (by norm_num)
  have he : (∫ x in Ioi a, F x ∂p.source) = 0 := by
    unfold F
    rw [integral_sub (hi.integrable (by norm_num)).integrableOn (integrable_const _),
      setIntegral_const,smul_eq_mul,mul_comm,Source.excess]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (Q_pos p a).ne').symm
  have hg : Integrable (fun x => F x ^2 - 2*d*F x) p.source :=
    hf.integrable_sq.sub (hh.const_mul (2*d))
  rw [show (fun x => (y-x)^2) = (fun x => F x ^2-2*d*F x+d^2) by
    funext x; unfold F d;ring]
  rw [integral_add hg.integrableOn (integrable_const _),
    integral_sub hf.integrable_sq.integrableOn (hh.integrableOn.const_mul _),integral_const_mul,
    he,mul_zero,sub_zero,setIntegral_const,smul_eq_mul,add_div]
  change spread p a+Q p a*d^2/Q p a=d^2+spread p a
  rw [mul_div_cancel_left₀ _ (Q_pos p _).ne',add_comm]

theorem new_effort (hp : p.σ = 5) (h₁ : 31.90+3.819 ≤ μ) (h₂ : μ ≤ 36) :
    0.04*(∫ x in Ioi 40.81, (μ+8.87-x)^2 ∂p.source) / Q p 40.81 ≤
      0.04*((36+8.87-40.81-0.59)^2+0.38) := by
  rw [mul_div_assoc,suffix_squared]
  obtain ⟨hl,hu,hv⟩ := suffix_moments hp
  have h₀ := pow_le_pow_left₀ (by linarith only [h₁,hu] : 0 ≤ μ+8.87-40.81-Source.excess p 40.81)
    (by linarith only [h₂,hl] : μ+8.87-40.81-Source.excess p 40.81 ≤ 36+8.87-40.81-0.59) 2
  exact mul_le_mul_of_nonneg_left (add_le_add h₀ hv.le) (by norm_num)

theorem new_score (hp : p.σ = 5) (h₁ : 31.90+3.819 ≤ μ) (h₂ : μ ≤ 36)
    {prior near far : ℝ} (hn : near ≤ (∫ x in (-8.87:ℝ)..8, upperRisk p x)+1e-11)
    (hf : far ≤ 0.00004) :
    prior + 0.04*(∫ x in Ioi 40.81, (μ+8.87-x)^2 ∂p.source) + Q p 40.81*(near+far) <
      prior + 0.656*Q p 40.81 := by
  have hh := (div_le_iff₀ (Q_pos _ _)).mp (new_effort hp h₁ h₂)
  have he : near+far < 0.1584 := by linarith only [hn,hf,upper_integral hp]
  linarith only [hh,mul_lt_mul_of_pos_left he (Q_pos p 40.81),Q_pos p 40.81]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22MergeIntegral.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
variable {m n s M N : ℝ}

def merger (m M s : ℝ) := M^2/m/(m+s)

theorem merger_identity (hm : 0 < m) (hs : 0 < s) (M : ℝ) :
    M^2/m-M^2/(m+s) = s*merger m M s := by
  unfold merger
  field_simp
  ring

theorem two_square (hm : 0 < m) (hn : 0 < n) (M N : ℝ) :
    (M+N)^2/(m+n) ≤ M^2/m+N^2/n := by
  rw [div_add_div _ _ hm.ne' hn.ne',div_le_div_iff₀ (add_pos hm hn) (mul_pos hm hn)]
  linarith only [sq_nonneg (n*M-m*N)]

theorem merger_sum (hm : 0 < m) (hn : 0 < n) (hs : 0 < s) (M N : ℝ) :
    merger (m+n) (M+N) s ≤ merger m M s + merger n N s := by
  unfold merger
  refine le_trans (div_le_div_of_nonneg_right (two_square hm hn M N)
    (by positivity : 0 ≤ m+n+s)) ?_
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hn]))
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hm]))

theorem merged_point (hm : 0 < m) (hn : 0 < n) (hs : 0 < s) (M N d : ℝ) :
    let u := (M+N)/(m+n+s)
    ((m+n+s)*u^2-2*(M+N)*u)-((m+n)*d^2-2*(M+N)*d) ≤
      s*(merger m M s + merger n N s) := by
  intro u
  apply le_trans _ (mul_le_mul_of_nonneg_left (merger_sum hm hn hs M N) hs.le)
  rw [←merger_identity (add_pos hm hn) hs]
  have hu : (m+n+s)*u^2-2*(M+N)*u = -(M+N)^2/(m+n+s) := by
    unfold u
    field_simp
    ring
  rw [hu,neg_div]
  have hf : 0 < m+n := add_pos hm hn
  have hh : -((m+n)*d^2-2*(M+N)*d) ≤ (M+N)^2/(m+n) := by
    rw [le_div_iff₀ hf]
    linarith only [sq_nonneg ((m+n)*d-(M+N))]
  linarith only [hh]

theorem merger_mean (hm : 0 < m) (M s : ℝ) :
    merger m M s = m/(m+s)*(M/m)^2 := by
  by_cases h : m+s = 0
  · simp [merger,h]
  unfold merger
  field_simp

theorem merger_small (hm : 0 < m) (hs : 0 < s) {d : ℝ} (hd : |M/m| ≤ d) :
    merger m M s ≤ d^2 := by
  rw [merger_mean hm]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hh
  exact le_trans (mul_le_of_le_one_left (sq_nonneg _)
    ((div_le_iff₀ (add_pos hm hs)).mpr (by linarith only [hs]))) hh

theorem merger_odds (hm : 0 < m) (hs : 0 < s) {d C : ℝ}
    (hd : |M/m| ≤ d) (ho : m/s ≤ C) :
    merger m M s ≤ d^2*(C/(1+C)) := by
  have hc := (div_pos hm hs).trans_le ho
  rw [merger_mean hm,mul_comm]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hh
  refine mul_le_mul hh ?_ (by positivity) (sq_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [(div_le_iff₀ hs).mp ho]

end Debit.Late

namespace Debit.Late
open Parameters
variable {p : Parameters} {T : ℝ → ℝ} {I : Set ℝ} {v a y s : ℝ}

def massAt (p : Parameters) (T : ℝ → ℝ) (I : Set ℝ) (y : ℝ) :=
  ∫ x in I, W y (T x) ∂p.source

def shiftAt (p : Parameters) (T : ℝ → ℝ) (I : Set ℝ) (v y : ℝ) :=
  ∫ x in I, (v-T x)*W y (T x) ∂p.source

def secondAt (p : Parameters) (T : ℝ → ℝ) (I : Set ℝ) (v y : ℝ) :=
  ∫ x in I, (v-T x)^2*W y (T x) ∂p.source

def load (p : Parameters) (T : ℝ → ℝ) (I : Set ℝ) (v y : ℝ) :=
  merger (massAt p T I y) (shiftAt p T I v y) (Q p 40.81*W y v)

theorem mass_int (p : Parameters) (ht : Measurable T) (y : ℝ) :
    Integrable (fun x => W y (T x)) p.source := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) ht.aemeasurable).mpr inferInstance
  exact (Zint (p.source.map T) y).comp_measurable ht

theorem shift_int (p : Parameters) (ht : Measurable T) (v y : ℝ) :
    Integrable (fun x => (v-T x)*W y (T x)) p.source := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) ht.aemeasurable).mpr inferInstance
  simp_rw [sub_mul]
  exact ((mass_int p ht y).const_mul v).sub ((Mint (p.source.map T) y).comp_measurable ht)

theorem second_int (p : Parameters) (ht : Measurable T) (v y : ℝ) :
    Integrable (fun x => (v-T x)^2*W y (T x)) p.source := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) ht.aemeasurable).mpr inferInstance
  have hm := (Mint (p.source.map T) y).comp_measurable ht
  have hq := (Qint (p.source.map T) y).comp_measurable ht
  apply ((hq.sub (hm.const_mul (2*v))).add ((mass_int p ht y).const_mul (v^2))).congr
  filter_upwards with x
  simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply]
  ring

theorem mass_at_pos (ht : Measurable T) (hi : 0 < p.source.real I) (y : ℝ) :
    0 < massAt p T I y := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (Wpos y (T x)).le)
    (mass_int p ht y).integrableOn).mpr
  rw [show Function.support (fun x => W y (T x)) = univ from
      eq_univ_iff_forall.mpr (fun x => (Wpos y (T x)).ne'),
    Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact bot_lt_iff_ne_bot.mpr (fun e => by simp [Measure.real,e] at hi)

theorem mass_add (p : Parameters) (ht : Measurable T) (ha : a ≤ s) (y : ℝ) :
    massAt p T (Iic s) y = massAt p T (Iic a) y + massAt p T (Ioc a s) y := by
  have hi := mass_int p ht y
  have hd : Disjoint (Iic a) (Ioc a s) :=
    disjoint_left.mpr fun _ hx hy => not_lt.mpr hx hy.1
  rw [massAt,←Iic_union_Ioc_eq_Iic ha,
    setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn]
  rfl

theorem shift_add (p : Parameters) (ht : Measurable T) (ha : a ≤ s) (v y : ℝ) :
    shiftAt p T (Iic s) v y = shiftAt p T (Iic a) v y + shiftAt p T (Ioc a s) v y := by
  have hi := shift_int p ht v y
  have hd : Disjoint (Iic a) (Ioc a s) :=
    disjoint_left.mpr fun _ hx hy => not_lt.mpr hx hy.1
  rw [shiftAt,←Iic_union_Ioc_eq_Iic ha,
    setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn]
  rfl

theorem group_price (p : Parameters) (ht : Measurable T) (I : Set ℝ) (v y d : ℝ) :
    secondAt p T I (v-d) y = secondAt p T I v y +
      (massAt p T I y*d^2-2*shiftAt p T I v y*d) := by
  have hu : Integrable (fun x => W y (T x)*d^2-2*((v-T x)*W y (T x))*d) p.source :=
    ((mass_int p ht y).mul_const (d^2)).sub
    (((shift_int p ht v y).const_mul 2).mul_const d)
  unfold secondAt
  simp_rw [show ∀ x, (v-d-T x)^2*W y (T x) = (v-T x)^2*W y (T x)+
    (W y (T x)*d^2-2*((v-T x)*W y (T x))*d) by intro x;ring]
  rw [integral_add (second_int p ht v y).integrableOn hu.integrableOn,
    integral_sub ((mass_int p ht y).mul_const _).integrableOn
      (((shift_int p ht v y).const_mul _).mul_const _).integrableOn,
    integral_mul_const,integral_mul_const,integral_const_mul]
  rfl

end Debit.Late

namespace Debit.Late
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {a v y s : ℝ}

def modified (T : ℝ → ℝ) (v x : ℝ) := if x ≤ 40.81 then T x else v

theorem modified_meas (ht : Measurable T) (v : ℝ) :
    Measurable (modified T v) :=
  ht.ite measurableSet_Iic measurable_const

theorem tailsplit {p : Parameters} {g : ℝ → ℝ} (hi : Integrable g p.source) (s : ℝ) :
    (∫ x, g x ∂p.source) = (∫ x in Iic s, g x ∂p.source) +
      (∫ x in Ioi s, g x ∂p.source) := by
  have hd : Disjoint (Iic s) (Ioi s) := disjoint_left.mpr fun _ hx hy =>
    not_lt.mpr (mem_Iic.mp hx) (mem_Ioi.mp hy)
  rw [←setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn,
    show Iic s ∪ Ioi s = univ from eq_univ_iff_forall.mpr (fun x => le_or_gt x s),setIntegral_univ]

theorem loss_split (p : Parameters) (ht : Measurable T) (y d : ℝ) :
    loss (p.source.map T) y d =
      secondAt p T (Iic 40.81) d y + secondAt p T (Ioi 40.81) d y := by
  unfold loss
  rw [integral_map ht.aemeasurable (by apply Continuous.aestronglyMeasurable;unfold W;fun_prop)]
  simp_rw [show ∀ x : ℝ, (T x-d)^2=(d-T x)^2 by intro;ring]
  exact tailsplit (second_int p ht d y) _

theorem trial_price (p : Parameters) (ht : Measurable T) (v y u : ℝ) :
    loss (p.source.map (modified T v)) y (v-u) =
      secondAt p T (Iic 40.81) (v-u) y + Q p 40.81*W y v*u^2 := by
  rw [loss_split p (modified_meas ht v)]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [modified,if_pos (mem_Iic.mp hx)]
  refine Eq.trans (b:=∫ _ in Ioi 40.81, W y v*u^2 ∂p.source) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [modified,if_neg (not_le.mpr (mem_Ioi.mp hx))]
    ring
  rw [setIntegral_const,smul_eq_mul,mul_assoc]
  rfl

theorem load_compare (p : Parameters) (ht : Measurable T) (ha : a < 40.81) (v y d : ℝ) :
    loss (p.source.map (modified T v)) y (post (p.source.map (modified T v)) y) ≤
      secondAt p T (Iic 40.81) d y + (Q p 40.81*W y v)*
        (load p T (Iic a) v y+load p T (Ioc a 40.81) v y) := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) (modified_meas ht v).aemeasurable).mpr inferInstance
  let m := massAt p T (Iic a) y
  let n := massAt p T (Ioc a 40.81) y
  let M := shiftAt p T (Iic a) v y
  let N := shiftAt p T (Ioc a 40.81) v y
  let s := Q p 40.81*W y v
  let u := (M+N)/(m+n+s)
  have hh : 0 < p.source.real (Iic a) :=
    lt_of_lt_of_le (Source.pos p (show a-1 < a by linarith)) (measureReal_mono Ioc_subset_Iic_self)
  have hm : 0 < m := mass_at_pos ht hh _
  have hn : 0 < n := mass_at_pos ht (Source.pos p ha) _
  have hs : 0 < s := mul_pos (Q_pos _ _) (Wpos _ _)
  have he := merged_point hm hn hs M N (v-d)
  have hr := group_price p ht (Iic 40.81) v y (v-d)
  rw [sub_sub_cancel,mass_add p ht ha.le,shift_add p ht ha.le] at hr
  refine le_trans (b:=loss (p.source.map (modified T v)) y (v-u)) ?_ ?_
  · rw [projection _ y (v-u)]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Zpos _ _).le)
  rw [trial_price p ht,group_price p ht,mass_add p ht ha.le,shift_add p ht ha.le,hr]
  change secondAt p T (Iic 40.81) v y + ((m+n)*u^2-2*(M+N)*u) + s*u^2 ≤
    secondAt p T (Iic 40.81) v y + ((m+n)*(v-d)^2-2*(M+N)*(v-d)) +
      s*(merger m M s+merger n N s)
  change (m+n+s)*u^2-2*(M+N)*u-((m+n)*(v-d)^2-2*(M+N)*(v-d)) ≤ _ at he
  linarith only [he]

end Debit.Late

namespace Debit.Late
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {v y : ℝ}

def sourcePrefix (p : Parameters) := p.source.restrict (Iic 40.81)

instance (p : Parameters) : IsFiniteMeasure (sourcePrefix p) := by
  unfold sourcePrefix
  infer_instance

theorem prefix_adm (ht : Remote.Policy p T h) : Admissible (sourcePrefix p) T h := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) ht.adm.sig.aemeasurable).mpr inferInstance
  have hc : Continuous h := by rw [ht.fit];exact post_cont _
  have hi : Integrable (Remote.score p T h) p.source :=
    (ht.adm.effort.const_mul _).add ht.adm.est.integral_prod_left
  exact admissible_of_row p.Kpos ht.adm.sig hc (by linarith [p.hs] : 0 ≤ 2*p.σ)
    ht.recv hi.integrableOn

theorem prefix_cost (ht : Remote.Policy p T h) :
    p.optimum = J (sourcePrefix p) (p.k^2) T h +
      ∫ x in Ioi 40.81, Remote.score p T h x ∂p.source := by
  have hi : Integrable (Remote.score p T h) p.source :=
    (ht.adm.effort.const_mul _).add ht.adm.est.integral_prod_left
  rw [←ht.best,cost,J_row ht.adm,finite_J_row (prefix_adm ht)]
  exact tailsplit hi _

theorem modified_adm (ht : Remote.Policy p T h) (v : ℝ) :
    Admissible p.source (modified T v) (post (p.source.map (modified T v))) := by
  letI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) ht.adm.sig.aemeasurable).mpr inferInstance
  have hc : Continuous h := by rw [ht.fit];exact post_cont _
  have hi : Integrable (Remote.score p T h) p.source :=
    (ht.adm.effort.const_mul _).add ht.adm.est.integral_prod_left
  have hs : Integrable (fun x => (v-x)^2) p.source := by
    simp_rw [show ∀ x, (v-x)^2=(x-v)^2 by intro;ring]
    exact (Source.integrable p v).integrable_sq
  have hh : Integrable (fun x => row (p.k^2) (R h) x v) p.source :=
    (hs.const_mul _).add (integrable_const _)
  apply fitted_admissible p.source_moment.1 (h:=h)
  apply admissible_of_row p.Kpos (modified_meas ht.adm.sig v) hc
    (by linarith [p.hs] : 0 ≤ 2*p.σ) ht.recv
  apply ((hi.indicator (measurableSet_Iic (a:=40.81))).add
    (hh.indicator (measurableSet_Ioi (a:=40.81)))).congr
  filter_upwards with x
  simp only [Pi.add_apply,indicator,Remote.score,modified,mem_Iic,mem_Ioi]
  rcases le_or_gt x 40.81 with hx|hx
  · rw [if_pos hx,if_neg (not_lt.mpr hx),if_pos hx,add_zero]
  rw [if_neg (not_le.mpr hx),if_pos hx,if_neg (not_le.mpr hx),zero_add]

theorem modified_effort (ht : Remote.Policy p T h) (v : ℝ) :
    (∫ x, (modified T v x-x)^2 ∂p.source) =
      (∫ x, (T x-x)^2 ∂sourcePrefix p) + (∫ x in Ioi 40.81, (v-x)^2 ∂p.source) := by
  rw [tailsplit (modified_adm ht v).effort 40.81]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [modified,if_pos (mem_Iic.mp hx)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [modified,if_neg (not_le.mpr (mem_Ioi.mp hx))]

theorem prefix_loss (p : Parameters) (ht : Measurable T) (h : ℝ → ℝ) (y : ℝ) :
    densityLoss ((sourcePrefix p).map T) h y = unitFactor*secondAt p T (Iic 40.81) (h y) y := by
  rw [law_density ht,secondAt,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [weighted,normalize]
  ring

end Debit.Late

namespace Debit.Late
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {v a : ℝ} {N F : ℝ → ℝ}

theorem translate_cost {f : ℝ → ℝ} (hi : Integrable f) (v : ℝ) :
    Integrable (fun z => f (v+z)) :=
  ((measurePreserving_add_left volume v).integrable_comp hi.aestronglyMeasurable).mpr hi

theorem load_density (p : Parameters) (ht : Measurable T) (h : ℝ → ℝ)
    (ha : a < 40.81) (v z : ℝ) :
    densityLoss (p.source.map (modified T v)) (post (p.source.map (modified T v))) (v+z) ≤
      densityLoss ((sourcePrefix p).map T) h (v+z) + Q p 40.81*
        (gaussianPDFReal 0 1 z*load p T (Iic a) v (v+z)+
         gaussianPDFReal 0 1 z*load p T (Ioc a 40.81) v (v+z)) := by
  have he : gaussianPDFReal 0 1 z = unitFactor * W (v+z) v := by
    rw [normalize]
    unfold W
    rw [zero_sub,show v-(v+z)= -z by ring]
  rw [density_loss_eq,prefix_loss _ ht,he]
  exact le_trans (mul_le_mul_of_nonneg_left (load_compare p ht ha v (v+z) (h (v+z)))
    norm_pos.le) (by apply le_of_eq;ring)

theorem merge_integral (ht : Remote.Policy p T h) (ha : a < 40.81)
    (hi : Integrable F) (hj : Integrable N)
    (hf : ∀ z, gaussianPDFReal 0 1 z*load p T (Iic a) v (v+z) ≤ F z)
    (hn : ∀ z, gaussianPDFReal 0 1 z*load p T (Ioc a 40.81) v (v+z) ≤ N z) :
    J p.source (p.k^2) (modified T v) (post (p.source.map (modified T v))) ≤
      J (sourcePrefix p) (p.k^2) T h + p.k^2*(∫ x in Ioi 40.81, (v-x)^2 ∂p.source) +
        Q p 40.81*((∫ z, N z)+(∫ z, F z)) := by
  have hh := finite_law_risk ht.adm.sig ht.adm.recv (prefix_adm ht).est
  have hm := law_risk (modified_adm ht v)
  have h₀ : Gaussian.risk (p.source.map (modified T v)) (post (p.source.map (modified T v))) ≤
      Gaussian.risk ((sourcePrefix p).map T) h + Q p 40.81*((∫ z, N z)+(∫ z, F z)) := by
    have hu : Integrable (fun x => Q p 40.81*(N x + F x)) volume := (hj.add hi).const_mul _
    unfold Gaussian.risk
    rw [←integral_add_left_eq_self (densityLoss _ (post _)) v,
      ←integral_add_left_eq_self (densityLoss _ h) v,←integral_add hj hi,←integral_const_mul,
      ←integral_add (translate_cost hh.1 v) hu]
    apply integral_mono (translate_cost hm.1 v) ((translate_cost hh.1 v).add hu)
    intro z
    apply le_trans (load_density p ht.adm.sig h ha v z)
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (Q_pos _ _).le
    exact le_trans (add_le_add (hf z) (hn z)) (add_comm _ _).le
  rw [J,J,modified_effort ht,hm.2,hh.2]
  linarith only [h₀]

end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22FarCap.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters
variable {p : Parameters} {T : ℝ → ℝ} {I : Set ℝ} {a v y : ℝ}

theorem square_partial (ht : Measurable T) (hm : 0 < massAt p T I y) (v : ℝ) :
    (shiftAt p T I v y)^2 / massAt p T I y ≤ secondAt p T I v y := by
  let d := shiftAt p T I v y / massAt p T I y
  have hh := group_price p ht I v y d
  have hn : 0 ≤ secondAt p T I (v-d) y :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Wpos _ _).le
  have he : massAt p T I y*d^2-2*shiftAt p T I v y*d =
      -((shiftAt p T I v y)^2 / massAt p T I y) := by
    unfold d
    field_simp
    ring
  rw [he] at hh
  linarith only [hh,hn]

theorem entropy_partial (ht : Measurable T) (hm : 0 < massAt p T I y)
    (hI : 0 < p.source.real I) :
    secondAt p T I y y / massAt p T I y ≤ -2*Real.log (massAt p T I y/p.source.real I) := by
  let m := massAt p T I y
  let P := m/p.source.real I
  let K := 2*(1+Real.log P)
  have hp : 0 < P := div_pos hm hI
  have he : (∫ x in I, (y-T x)^2*W y (T x)+K*W y (T x) ∂p.source) ≤
      ∫ _ in I, 2*P ∂p.source := by
    apply integral_mono ((second_int p ht y y).add ((mass_int p ht y).const_mul _)).integrableOn
      (integrable_const _)
    intro x
    have hw := Wpos y (T x)
    have hh := Real.log_le_sub_one_of_pos (div_pos hp hw)
    rw [Real.log_div hp.ne' hw.ne',show Real.log (W y (T x)) = -((y-T x)^2)/2 by
      rw [W,Real.log_exp];ring] at hh
    have h₀ := (le_div_iff₀ hw).mp (show Real.log P- -((y-T x)^2)/2+1 ≤ P/W y (T x)
      by linarith only [hh])
    change (y-T x)^2*W y (T x)+K*W y (T x) ≤ 2*P
    unfold K
    linarith only [h₀]
  rw [integral_add (second_int p ht y y).integrableOn
      ((mass_int p ht y).const_mul _).integrableOn,integral_const_mul,setIntegral_const,
    smul_eq_mul,mul_comm _ (2*P),mul_assoc 2 P,show P*p.source.real I=m from div_mul_cancel₀ _ hI.ne'] at he
  change secondAt p T I y y+2*(1+Real.log P)*m ≤ 2*m at he
  change secondAt p T I y y/m ≤ -2*Real.log P
  rw [div_le_iff₀ (show 0 < m from hm)]
  linarith only [he]

theorem good_bound (ht : Measurable T) (hg : 0.01 < p.source.real (good a T)) (y : ℝ) :
    0.01*Real.exp (-((|y|+8)^2)/2) ≤ massAt p T (Iic a) y := by
  have hh := mul_le_mul_of_nonneg_right hg.le (Real.exp_pos (-((|y|+8)^2)/2)).le
  apply hh.trans
  rw [←smul_eq_mul,←setIntegral_const]
  refine le_trans ?_ (setIntegral_mono_set (mass_int p ht y).integrableOn
    (.of_forall fun _ => (Wpos _ _).le) (.of_forall fun _ hx => (show _ ∈ good a T from hx).1))
  apply setIntegral_mono_on (integrable_const _) (mass_int p ht y).integrableOn (good_set ht a)
  intro x hx
  apply Real.exp_le_exp.mpr
  have hh' : |T x-y| ≤ |y|+8 := by
    linarith only [abs_sub (T x) y,(show |T x| ≤ 8 from hx.2)]
  have he := pow_le_pow_left₀ (abs_nonneg _) hh' 2
  rw [sq_abs] at he
  linarith only [he]

theorem second_cap (ht : Measurable T) (hg : 0.01 < p.source.real (good a T)) (y : ℝ) :
    secondAt p T (Iic a) y y / massAt p T (Iic a) y ≤ (|y|+8)^2+2*Real.log 100 := by
  have hi : 0 < p.source.real (Iic a) :=
    lt_trans (by norm_num) (hg.trans_le (measureReal_mono inter_subset_left))
  have hm := mass_at_pos ht hi y
  apply (entropy_partial ht hm hi).trans
  have hs := Real.log_le_log (show 0 < 0.01*Real.exp (-((|y|+8)^2)/2) by positivity)
    ((good_bound ht hg y).trans (le_div_iff₀ hi |>.mpr (mul_le_of_le_one_right hm.le measureReal_le_one)))
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,
    show (0.01:ℝ)=100⁻¹ by norm_num,Real.log_inv] at hs
  linarith only [hs]

end Debit.Late

namespace Debit.Late
open Parameters
variable {p : Parameters} {T : ℝ → ℝ} {I : Set ℝ} {a μ y : ℝ}

theorem shift_move (p : Parameters) (ht : Measurable T) (I : Set ℝ) (y u v : ℝ) :
    shiftAt p T I v y = shiftAt p T I u y+(v-u)*massAt p T I y := by
  unfold shiftAt massAt
  rw [←integral_const_mul,←integral_add (shift_int p ht _ _).integrableOn
    ((mass_int p ht _).const_mul _).integrableOn]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem log100 : Real.log 100 ≤ 5 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  have he := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5
  rw [←Real.exp_nat_mul,mul_one] at he
  exact le_trans (by norm_num) (he.trans (Real.exp_le_exp.mpr (by norm_num)))

theorem far_moment (ht : Measurable T) (hg : 0.01 < p.source.real (good a T)) (y : ℝ) :
    |shiftAt p T (Iic a) y y/massAt p T (Iic a) y| ≤ |y|+12 := by
  have hi : 0 < p.source.real (Iic a) :=
    lt_trans (by norm_num) (hg.trans_le (measureReal_mono inter_subset_left))
  have hm := mass_at_pos ht hi y
  have hh := div_le_div_of_nonneg_right (square_partial ht hm y) hm.le
  rw [div_div,←sq,←div_pow] at hh
  have he := hh.trans (second_cap ht hg y)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [he,log100,abs_nonneg y]

theorem far_posterior (ht : Measurable T) (hg : 0.01 < p.source.real (good a T)) (y : ℝ) :
    |shiftAt p T (Iic a) 0 y/massAt p T (Iic a) y| ≤ 2*|y|+12 := by
  have hi : 0 < p.source.real (Iic a) :=
    lt_trans (by norm_num) (hg.trans_le (measureReal_mono inter_subset_left))
  have hm := mass_at_pos ht hi y
  rw [shift_move p ht _ _ y,add_div,mul_div_cancel_right₀ _ hm.ne',zero_sub]
  apply le_trans (abs_add_le _ _)
  rw [abs_neg]
  linarith only [far_moment ht hg y]

theorem far_size (ht : Measurable T) (hg : 0.01 < p.source.real (good a T))
    (hμ : μ ∈ Icc (0:ℝ) 36) (z : ℝ) :
    |shiftAt p T (Iic a) (μ+8.87) (μ+8.87+z) / massAt p T (Iic a) (μ+8.87+z)| ≤
      147+2*|z| := by
  have hi : 0 < p.source.real (Iic a) :=
    lt_trans (by norm_num) (hg.trans_le (measureReal_mono inter_subset_left))
  have hm := mass_at_pos ht hi (μ+8.87+z)
  rw [shift_move p ht _ _ 0,add_div,mul_div_cancel_right₀ _ hm.ne',sub_zero]
  apply le_trans (abs_add_le _ _)
  have hh : |μ+8.87| ≤ 44.87 := by
    rw [abs_le]
    constructor <;> linarith only [hμ.1,hμ.2]
  linarith only [hh,far_posterior ht hg (μ+8.87+z),abs_add_le (μ+8.87) z]

end Debit.Late

namespace Debit.Late
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {r a c μ v y z d : ℝ}

theorem separation (hd : 16.4 ≤ d) (hz : -6.5 ≤ z) :
    d^2*Real.exp (-(d+z)^2/2) ≤ 16.4^2*Real.exp (-(16.4+z)^2/2) := by
  have hh : d^2 ≤ 16.4^2*Real.exp ((d+z)^2/2-(16.4+z)^2/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg _))
    linarith only [hd,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hz),sq_nonneg (d-16.4)]
  have he := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(d+z)^2/2)).le
  rw [mul_assoc,←Real.exp_add,show (d+z)^2/2-(16.4+z)^2/2 + -(d+z)^2/2 = -(16.4+z)^2/2 by ring] at he
  exact he

theorem decreasing_tail (hd : 16.4 ≤ d) :
    d^2*TableBound.Q (d-6.5) ≤ 16.4^2*TableBound.Q 9.9 := by
  have h₁ := Resolution.tail_integral (-6.5) (-d)
  have h₂ := Resolution.tail_integral (-6.5) (-16.4)
  rw [show (-6.5:ℝ)- -d=d-6.5 by ring] at h₁
  rw [show (-6.5:ℝ)- -16.4=9.9 by norm_num] at h₂
  rw [←h₁.2,←h₂.2,←integral_const_mul,←integral_const_mul]
  apply setIntegral_mono_on (h₁.1.const_mul _) (h₂.1.const_mul _) measurableSet_Ici
  intro z hz
  rw [normalize,normalize]
  have hh := mul_le_mul_of_nonneg_left (separation hd (mem_Ici.mp hz)) norm_pos.le
  unfold W
  rw [show -d-z= -(d+z) by ring,show (-16.4:ℝ)-z= -(16.4+z) by ring,neg_sq,neg_sq]
  linarith only [hh]

theorem Long.decay_upper (L : Long p T h r a c μ) (hz : -6.5 ≤ z) :
    secondAt p T (Iic a) (μ+8.87) (μ+8.87+z) ≤ 16.4^2*Real.exp (-(16.4+z)^2/2) := by
  have hn : ∀ᵐ x ∂p.source, x ≠ a := by simp [ae_iff]
  let e := 16.4^2*Real.exp (-(16.4+z)^2/2)
  refine le_trans (b:=∫ _ in Iic a, e ∂p.source) ?_ ?_
  · apply integral_mono_ae (second_int p L.policy.adm.sig _ _).integrableOn (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae hn] with x hx hx'
    rw [W,show T x-(μ+8.87+z) = -(μ+8.87-T x+z) by ring,neg_sq]
    exact separation (L.far (lt_of_le_of_ne hx hx')) hz
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_of_le_one_left (by unfold e;positivity) measureReal_le_one

theorem Long.far_positive (L : Long p T h r a c μ) (hz : -6.5 ≤ z) :
    gaussianPDFReal 0 1 z*load p T (Iic a) (μ+8.87) (μ+8.87+z) ≤
      16.4^2*gaussianPDFReal (-16.4) 1 z/Outer.Q p 40.81 := by
  let v := μ+8.87
  have hi : 0 < p.source.real (Iic a) :=
    lt_of_lt_of_le (Source.pos p L.first) (measureReal_mono Ioc_subset_Iic_self)
  have hm := mass_at_pos L.policy.adm.sig hi (v+z)
  have hs := mul_pos (Outer.Q_pos p 40.81) (Wpos (v+z) v)
  have hh := (square_partial L.policy.adm.sig hm v).trans (L.decay_upper hz)
  have hu := div_le_div₀ (by positivity) hh hs (le_add_of_nonneg_left hm.le)
  refine le_trans (mul_le_mul_of_nonneg_left hu (gaussianPDFReal_nonneg ..)) ?_
  unfold v
  rw [normalize,normalize,W,W,W,show μ+8.87-(μ+8.87+z)= -z by ring,
    show (-16.4:ℝ)-z= -(16.4+z) by ring,zero_sub,neg_sq,neg_sq]
  have hp := Outer.Q_pos p 40.81
  apply le_of_eq
  field_simp

end Debit.Late

namespace Debit.Late.Long
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {r a c μ z : ℝ}

theorem far_upper (L : Long p T h r a c μ) (ho : p.optimum ≤ 0.167) (hμ : μ ≤ 36) (z : ℝ) :
    gaussianPDFReal 0 1 z*load p T (Iic a) (μ+8.87) (μ+8.87+z) ≤ farBound p z := by
  unfold farBound
  rcases lt_or_ge z (-6.5) with hz|hz
  · rw [indicator_of_mem (show z ∈ Iio (-6.5) from hz),
      indicator_of_notMem (show z ∉ Ici (-6.5) from not_le.mpr hz),add_zero,leftLine,mul_comm _ (gaussianPDFReal _ _ _)]
    have hg := (enough_mass L.policy L.scale L.cost ho (by linarith only [L.start.1] : 1 ≤ a)).2
    have hi : 0 < p.source.real (Iic a) :=
      lt_trans (by norm_num) (hg.trans_le (measureReal_mono inter_subset_left))
    have hh := far_size L.policy.adm.sig hg
      (show μ ∈ Icc (0:ℝ) 36 from ⟨by linarith only [L.μlow],hμ⟩) z
    apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg ..)
    exact (merger_small (mass_at_pos L.policy.adm.sig hi _)
      (mul_pos (Q_pos _ _) (Wpos _ _)) hh).trans (far_line hz)
  rw [indicator_of_notMem (show z ∉ Iio (-6.5) from not_lt.mpr hz),
    indicator_of_mem (show z ∈ Ici (-6.5) from hz),zero_add]
  exact L.far_positive hz

end Debit.Late.Long

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Deletion.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters Rows
variable {p : Parameters} {T h : ℝ → ℝ} {r a c μ d x : ℝ}

theorem deleted_mass (hp : p.σ = 5) (ha : a ≤ 32.04) :
    Q p 40.81 ≤ 0.000003*Source.mass p a 40.81 := by
  have h₀ := (area_bound (x:=49400) (a:=6266570686577501256039092)
    (b:=6266570686577501256039096) (by decide +kernel)).2
  have h₁ := (area_bound (x:=40810) (a:=6266570686577499191065244)
    (b:=6266570686577499191065248) (by decide +kernel)).1
  rw [show coord 49400 = 49.4 by norm_num [coord]] at h₀
  rw [show coord 40810 = 40.81 by norm_num [coord]] at h₁
  push_cast at h₀ h₁
  have hh : Q p 40.81-Q p 49.4 ≤ massUnit p*2065000000 := by
    rw [Gap.amount hp (by norm_num)]
    apply mul_le_mul_of_nonneg_left _ (massUnit_pos p).le
    linarith only [h₀,h₁]
  have hl := (div_lt_iff₀ (Q_pos _ _)).mp (Q_small hp)
  have hu : Q p 40.99 ≤ Q p 40.81 := measureReal_mono (Ioi_subset_Ioi (by norm_num))
  linarith only [hh,hl,hu,massUnit_pos p,Source.interval_bound hp ha le_rfl]

theorem recenter (d : ℝ) (hx : 0 ≤ x) :
    Real.exp (-0.0004*x)*((d+0.0004)*lik 0 d) ≤ (d+0.0004)*lik x d := by
  unfold lik
  rw [mul_left_comm,←Real.exp_add]
  rcases le_total 0 (d+0.0004) with hd|hd
  · apply mul_le_mul_of_nonneg_left _ hd
    apply Real.exp_le_exp.mpr
    linarith only [mul_nonneg hd hx]
  apply mul_le_mul_of_nonpos_left _ hd
  apply Real.exp_le_exp.mpr
  linarith only [mul_nonpos_of_nonpos_of_nonneg hd hx]

namespace Long
variable (L : Long p T h r a c μ)
include L

theorem pre : a < 40.81 := by linarith only [L.start.2]

theorem range_ae : ∀ᵐ x ∂p.source.restrict (Ioc a c), |T x-μ| ≤ 0.42 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_branch p L.full] with x hx hx'
  have hh := fluctuation_bound p L.next L.outward L.length (Ioc_subset_Icc_self hx)
  rwa [fluctuation,L.mean,←hx'] at hh

theorem deleted_den :
    (1-0.42^2/2)*Source.mass p a 40.81 ≤
      ∫ x in Ioc a 40.81, lik 0 (T x-μ) ∂p.source := by
  have hs : Ioc a (40.81:ℝ) ⊆ Ioc a c := Ioc_subset_Ioc le_rfl L.finish
  rw [mul_comm,Source.mass,←smul_eq_mul,←setIntegral_const]
  apply integral_mono_ae (integrable_const _) (lik_integrable p L.policy.adm.sig _ _).integrableOn
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) L.range_ae] with x hx
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [hh]

theorem deleted_num :
    |∫ x in Ioc a 40.81, (T x-μ)*lik 0 (T x-μ) ∂p.source| ≤
      0.42*(0.0012/2*(Source.mass p a 40.81+Q p 40.81)+Q p 40.81) := by
  let f := fun x => (T x-μ)*lik 0 (T x-μ)
  have hi : Integrable f p.source := moment_integrable p L.policy.adm.sig _ _
  have he := integral_num p L.next L.full 0
  have hd : Disjoint (Ioc a (40.81:ℝ)) (Ioc 40.81 c) :=
    disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy.1
  have hj : Ioc a 40.81 ∪ Ioc 40.81 c = Ioc a c := Ioc_union_Ioc_eq_Ioc L.pre.le L.finish
  have hm : Source.mass p a c ≤ Source.mass p a 40.81+Q p 40.81 := by
    unfold Source.mass
    rw [←hj,measureReal_union hd measurableSet_Ioc]
    exact add_le_add le_rfl (measureReal_mono Ioc_subset_Ioi_self)
  rw [L.mean,←hj,setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn] at he
  have ht : |∫ x in Ioc 40.81 c, f x ∂p.source| ≤ 0.42*Q p 40.81 := by
    rw [←Real.norm_eq_abs]
    refine le_trans (b:=∫ _ in Ioc 40.81 c, (0.42:ℝ) ∂p.source) ?_ ?_
    · apply norm_integral_le_of_norm_le (integrable_const _)
      have hs : Ioc (40.81:ℝ) c ⊆ Ioc a c := Ioc_subset_Ioc L.pre.le le_rfl
      filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) L.range_ae] with x hx
      unfold f lik
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      apply le_trans _ hx
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by
        rw [mul_zero];linarith only [sq_nonneg (T x-μ)]))
    rw [setIntegral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (measureReal_mono Ioc_subset_Ioi_self) (by norm_num)
  have hu : |num p L.f a c 0| ≤ 0.42*(0.0012/2) := by
    linarith only [num_bound p L.next L.outward L.length,var_small L.scale L.start.1 L.next L.outward]
  have hh := mul_le_mul hm hu (abs_nonneg _) (add_pos (Source.pos _ L.pre) (Q_pos p _)).le
  rw [←abs_of_pos (Source.pos p L.next),←abs_mul] at hh
  change |∫ x in Ioc a 40.81, f x ∂p.source| ≤ _
  change (∫ x in Ioc a 40.81, f x ∂p.source)+(∫ x in Ioc 40.81 c, f x ∂p.source) = _ at he
  rw [eq_sub_of_add_eq he]
  exact le_trans (abs_sub _ _) (by linarith only [hh,ht])
end Long
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22NearCap.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {r a c μ d x z : ℝ}

theorem raw_lik (μ x t : ℝ) :
    W (μ+x) t = Real.exp (-x^2/2)*lik x (t-μ) := by
  unfold W lik
  rw [←Real.exp_add];congr 1;ring

theorem near_lik (μ z : ℝ) :
    Real.exp (-(z+8.87)^2/2) =
      Real.exp (-8.87*(z+8.87/2))*W (μ+(z+8.87)) (μ+8.87) := by
  unfold W
  rw [←Real.exp_add];congr 1;ring

namespace Long
variable (L : Long p T h r a c μ)
include L

theorem pre_range :
    ∀ᵐ x ∂p.source.restrict (Ioc a 40.81), |T x-μ| ≤ 0.42 :=
  ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl L.finish) le_rfl) L.range_ae

theorem pre_mass (hx : 0 ≤ x) :
    massAt p T (Ioc a 40.81) (μ+x) ≤ Q p 31.90*A x*Real.exp (-x^2/2) := by
  have hh : Source.mass p a c ≤ Q p 31.90 :=
    measureReal_mono (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi L.start.1))
  have hu := den_upper p L.next L.outward L.length
    (var_small L.scale L.start.1 L.next L.outward).le x
  rw [abs_of_nonneg hx] at hu
  have hd : 0 ≤ den p L.f a c x := div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
    (Source.pos _ L.next).le
  have ht := integral_lik p L.next L.full x
  rw [L.mean] at ht
  unfold massAt
  simp_rw [raw_lik]
  rw [integral_const_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul hh hu hd (Q_pos p _).le)
  rw [←ht]
  exact setIntegral_mono_set (lik_integrable p L.policy.adm.sig μ x).integrableOn
    (.of_forall fun _ => (Real.exp_pos _).le)
    (.of_forall fun _ hy => Ioc_subset_Ioc le_rfl L.finish hy)

theorem near_odds (hz : -8.87 ≤ z) :
    massAt p T (Ioc a 40.81) (μ+8.87+z) / (Q p 40.81*W (μ+8.87+z) (μ+8.87)) ≤
      B p z := by
  rw [div_le_iff₀ (mul_pos (Q_pos _ _) (Wpos _ _)),
    show μ+8.87+z=μ+(z+8.87) by ring]
  refine le_trans (L.pre_mass (by linarith only [hz])) (le_of_eq ?_)
  rw [near_lik μ z,B]
  have hp := (Q_pos p 40.81).ne'
  field_simp

theorem recenter_zero :
    0 ≤ ∫ x in Ioc a 40.81, (T x-μ+0.0004)*lik 0 (T x-μ) ∂p.source := by
  simp_rw [add_mul]
  rw [integral_add (moment_integrable p L.policy.adm.sig _ _).integrableOn
    ((lik_integrable p L.policy.adm.sig μ 0).const_mul _).integrableOn,integral_const_mul]
  linarith only [(abs_le.mp L.deleted_num).1,L.deleted_den,deleted_mass L.scale L.start.2,
    Source.pos p L.pre]

theorem recenter_at (hx : 0 ≤ x) :
    0 ≤ ∫ y in Ioc a 40.81, (T y-μ+0.0004)*W (μ+x) (T y) ∂p.source := by
  have hi (z : ℝ) : Integrable (fun y => (T y-μ+0.0004)*lik z (T y-μ)) p.source := by
    simp_rw [add_mul]
    exact (moment_integrable p L.policy.adm.sig μ z).add
      ((lik_integrable p L.policy.adm.sig μ z).const_mul _)
  simp_rw [raw_lik,mul_left_comm (_+0.0004) (Real.exp _)]
  rw [integral_const_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  refine le_trans (mul_nonneg (Real.exp_pos (-0.0004*x)).le L.recenter_zero) ?_
  rw [←integral_const_mul]
  exact integral_mono ((hi 0).const_mul _).integrableOn (hi x).integrableOn
    (fun _ => recenter _ hx)

end Long
end Debit.Late

namespace Debit.Late.Long
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {r a c μ y z : ℝ}

variable (L : Long p T h r a c μ)
include L

theorem near_mean (y : ℝ) :
    |shiftAt p T (Ioc a 40.81) (μ+8.87) y / massAt p T (Ioc a 40.81) y| ≤ 9.29 := by
  rw [abs_div,abs_of_pos (mass_at_pos L.policy.adm.sig (Source.pos p L.pre) _),
    div_le_iff₀ (mass_at_pos L.policy.adm.sig (Source.pos p L.pre) _),massAt,
    ←integral_const_mul,shiftAt,←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((mass_int p L.policy.adm.sig y).const_mul _).integrableOn
  filter_upwards [L.pre_range] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Wpos _ _)]
  apply mul_le_mul_of_nonneg_right _ (Wpos _ _).le
  rw [abs_le] at hx ⊢
  constructor <;> linarith only [hx.1,hx.2]

theorem near_tight (hy : μ ≤ y) :
    |shiftAt p T (Ioc a 40.81) (μ+8.87) y / massAt p T (Ioc a 40.81) y| ≤ 8.87+0.0004 := by
  have hm := mass_at_pos L.policy.adm.sig (Source.pos p L.pre) y
  have hs : 0 ≤ shiftAt p T (Ioc a 40.81) (μ+8.87) y := by
    apply integral_nonneg_of_ae
    filter_upwards [L.pre_range] with x hx
    exact mul_nonneg (by linarith only [(abs_le.mp hx).2]) (Wpos _ _).le
  rw [abs_of_nonneg (div_nonneg hs hm.le),div_le_iff₀ hm]
  apply sub_nonneg.mp
  rw [massAt,shiftAt,←integral_const_mul,←integral_sub
    ((mass_int p L.policy.adm.sig _).const_mul _).integrableOn
    (shift_int p L.policy.adm.sig _ _).integrableOn]
  have ht := L.recenter_at (sub_nonneg.mpr hy)
  rw [add_sub_cancel] at ht
  refine le_trans ht (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem near_small (z : ℝ) : load p T (Ioc a 40.81) (μ+8.87) (μ+8.87+z) ≤ 9.29^2 :=
  merger_small (mass_at_pos L.policy.adm.sig (Source.pos p L.pre) _)
    (mul_pos (Q_pos _ _) (Wpos _ _)) (L.near_mean _)

theorem near_upper (hz : -8.87 ≤ z) :
    gaussianPDFReal 0 1 z*load p T (Ioc a 40.81) (μ+8.87) (μ+8.87+z) ≤ upperRisk p z := by
  have hh := merger_odds (mass_at_pos L.policy.adm.sig (Source.pos p L.pre) _)
    (mul_pos (Q_pos _ _) (Wpos _ _))
    (L.near_tight (by linarith only [hz] : μ ≤ μ+8.87+z)) (L.near_odds hz)
  rw [upperRisk,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (gaussianPDFReal_nonneg ..)

end Debit.Late.Long

namespace Debit.Late
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {r a c μ : ℝ}

def nearBand := Ioc (-8.87:ℝ) 8
def nearBound (p : Parameters) (z : ℝ) :=
  nearBand.indicator (upperRisk p) z +
  nearBandᶜ.indicator (fun x => gaussianPDFReal 0 1 x * 9.29^2) z

theorem near_int (p : Parameters) : Integrable (nearBound p) := by
  have hi : IntegrableOn (upperRisk p) nearBand :=
    (upper_cont p).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hi).add
    (((integrable_gaussianPDFReal 0 1).mul_const _).indicator measurableSet_Ioc.compl)

theorem near_tail :
    (∫ z in nearBandᶜ, gaussianPDFReal 0 1 z * 9.29^2) < 1e-11 := by
  have he : (∫ z in nearBandᶜ, gaussianPDFReal 0 1 z * 9.29^2) =
      ∫ _ in nearBandᶜ, (9.29:ℝ)^2 ∂noise := by
    unfold nearBand
    rw [←integral_indicator measurableSet_Ioc.compl,←integral_indicator measurableSet_Ioc.compl,
      noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
    apply integral_congr_ae
    filter_upwards with z
    simp only [indicator,smul_eq_mul]
    split <;> simp
  have hs : nearBandᶜ ⊆ (Ioc (-8:ℝ) 8)ᶜ :=
    compl_subset_compl.mpr (Ioc_subset_Ioc (by norm_num) le_rfl)
  have hi : Integrable (fun z => 2*(z^2-1)) noise :=
    (unit_second.1.sub (integrable_const _)).const_mul _
  rw [he]
  refine lt_of_le_of_lt (setIntegral_mono_set (integrable_const _)
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ h => hs h)) ?_
  refine lt_of_le_of_lt (b:=∫ z in (Ioc (-8:ℝ) 8)ᶜ, 2*(z^2-1) ∂noise) ?_ ?_
  · apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioc.compl
    intro z hz
    have hh : 8 ≤ |z| := by
      exact le_of_not_gt fun hsmall => hz ⟨(abs_lt.mp hsmall).1,(abs_lt.mp hsmall).2.le⟩
    have hu := pow_le_pow_left₀ (by norm_num) hh 2
    rw [sq_abs] at hu
    linarith only [hu]
  rw [integral_const_mul]
  linarith only [Gap.Lift.eight_moment]

theorem near_total (p : Parameters) :
    (∫ z, nearBound p z) ≤ (∫ z in (-8.87:ℝ)..8, upperRisk p z)+1e-11 := by
  have hi : IntegrableOn (upperRisk p) nearBand :=
    (upper_cont p).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold nearBound nearBand
  rw [integral_add ((integrable_indicator_iff measurableSet_Ioc).mpr hi)
    (((integrable_gaussianPDFReal 0 1).mul_const _).indicator measurableSet_Ioc.compl),
    integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc.compl,
    intervalIntegral.integral_of_le (by norm_num)]
  exact add_le_add le_rfl near_tail.le

theorem Long.near (L : Long p T h r a c μ) (z : ℝ) :
    gaussianPDFReal 0 1 z*load p T (Ioc a 40.81) (μ+8.87) (μ+8.87+z) ≤ nearBound p z := by
  unfold nearBound
  by_cases hz : z ∈ nearBand
  · rw [indicator_of_mem hz,indicator_of_notMem (show z ∉ nearBandᶜ from fun h => h hz),add_zero]
    exact L.near_upper hz.1.le
  rw [indicator_of_notMem hz,indicator_of_mem (show z ∈ nearBandᶜ from hz),zero_add]
  exact mul_le_mul_of_nonneg_left (L.near_small z) (gaussianPDFReal_nonneg ..)

end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22RiskFloor.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late.Long
open Parameters Trace
variable {p : Parameters} {T h : ℝ → ℝ} {r a c x μ z : ℝ}

def opp (T : ℝ → ℝ) (μ z x : ℝ) := (T x-μ)*lik z (T x-μ)

variable (L : Long p T h r a c μ)
include L

theorem expired :
    (∫ x in Iic a, term μ 1.65 (-2.48) (T x) ∂p.source) ≤ 1e-16 := by
  have hn : ∀ᵐ x ∂p.source, x ≠ a := by simp [ae_iff]
  rw [←show (∫ _ : ℝ, (1e-16:ℝ) ∂p.source) = 1e-16 by simp]
  refine le_trans ?_ (setIntegral_le_integral (s:=Iic a) (integrable_const _)
    (.of_forall fun _ => show (0:ℝ) ≤ 1e-16 by norm_num))
  apply integral_mono_ae (term_formula L.policy.adm.sig _ _ _).1.integrableOn (integrable_const _)
  filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae hn] with x hx hx'
  rw [weight_eq,sub_neg_eq_add,show T x-μ = -(μ-T x) by ring]
  exact elapsed (L.below (lt_of_le_of_ne hx hx'))

theorem center_mass (z : ℝ) :
    (∫ x in Ioc a c, lik z (T x-μ) ∂p.source) = Source.mass p a c * den p L.f a c z := by
  have he := integral_lik p L.next L.full z
  rwa [L.mean] at he

theorem current_high :
    (∫ x in Ioc a c, term μ 1.65 (-2.48) (T x) ∂p.source) ≤
      2.90 * (Source.mass p a c * 1.01) := by
  have hs := var_small L.scale L.start.1 L.next L.outward
  have hu := den_upper p L.next L.outward L.length hs.le 1.65
  rw [abs_of_nonneg (by norm_num)] at hu
  refine le_trans (b:=∫ x in Ioc a c, 2.90 * lik 1.65 (T x-μ) ∂p.source) ?_ ?_
  · apply integral_mono_ae (term_formula L.policy.adm.sig _ _ _).1.integrableOn
      ((lik_integrable p L.policy.adm.sig μ 1.65).const_mul _).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_branch p L.full] with x hx hx'
    have hh := fluctuation_bound p L.next L.outward L.length (Ioc_subset_Icc_self hx)
    rw [fluctuation,L.mean,←hx'] at hh
    rw [weight_eq]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp hh).1]) (Real.exp_pos _).le
  rw [integral_const_mul,L.center_mass]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu.trans A_at)
    (Source.pos _ L.next).le) (by norm_num)

theorem later_high :
    (1-2.48/4.2)*(∫ x in Ioi c, opp T μ 1.65 x ∂p.source) ≤
      -(∫ x in Ioi c, term μ 1.65 (-2.48) (T x) ∂p.source) := by
  rw [←integral_const_mul,←integral_neg]
  apply setIntegral_mono_on ((moment_integrable p L.policy.adm.sig μ 1.65).const_mul _).integrableOn
    ((term_formula L.policy.adm.sig _ _ _).1.neg.integrableOn) measurableSet_Ioi
  intro x hx
  rw [Pi.neg_apply,weight_eq,←neg_mul,show -(μ-T x- -2.48)=T x-μ-2.48 by ring]
  exact hind (L.above hx)

theorem cap : (∫ x in Ioi c, opp T μ 1.65 x ∂p.source) ≤ 8*Source.mass p a c := by
  have hh := (nonneg_int L.policy (μ:=μ) (z:=1.65) (w:=-2.48)).mpr
    (by rw [sub_neg_eq_add];exact L.obs)
  rw [split_int (term_formula L.policy.adm.sig _ _ _).1 L.next] at hh
  linarith only [hh,L.expired,L.current_high,L.later_high,scale_low L.scale L.start.2 L.finish]

theorem opposing (hz : z ≤ 1.65) :
    (∫ x in Ioi c, opp T μ z x ∂p.source) / Source.mass p a c ≤
      8*Real.exp (4.2*(z-1.65)) := by
  rw [div_le_iff₀ (Source.pos p L.next),mul_comm 8,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left L.cap (Real.exp_pos _).le)
  rw [←integral_const_mul]
  exact setIntegral_mono_on (moment_integrable p L.policy.adm.sig μ z).integrableOn
    ((moment_integrable p L.policy.adm.sig μ 1.65).const_mul _).integrableOn
    measurableSet_Ioi (fun _ hx => decay (L.above hx) hz)

end Debit.Late.Long

namespace Debit.Late
variable {x d m₁ m₂ : ℝ}

def delta (x : ℝ) := previous x-0.0004-adverse x

theorem adverse_pos (x : ℝ) : 0 < adverse x := by
  unfold adverse
  positivity

theorem delta_cap (x : ℝ) : delta x ≤ 7.57 := by
  have hh : previous x ≤ 7.57 := by
    rw [previous,div_le_iff₀ (add_pos (A_pos _) (b_pos _))]
    linarith only [A_pos x]
  unfold delta
  linarith only [hh,adverse_pos x]

theorem earlier_cap (hd : 7.57 ≤ d) :
    0 ≤ (d-delta x)*lik (-x) (-d) :=
  mul_nonneg (sub_nonneg.mpr ((delta_cap x).trans hd)) (Real.exp_pos _).le

theorem later_cap (hd : 4.2 ≤ d) :
    -(1+8.65/4.2)*(d*lik (-x) d) ≤ (-d-delta x)*lik (-x) d := by
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd,delta_cap x]) (Real.exp_pos _).le

theorem pair_lower (ha : 0 < m₁) (hb : 0 < m₂) (ho : b x/A x ≤ m₂/m₁) :
    adverse x*m₁ ≤ (-0.0004-delta x)*m₁+(7.57-delta x)*m₂ := by
  have hp := pairwise (μ:=0) ha hb le_rfl le_rfl ho le_rfl
  rw [le_sub_comm,div_le_iff₀ (add_pos ha hb)] at hp
  unfold delta
  linarith only [hp,mul_pos (adverse_pos x) hb]

theorem factor_shift (x G d : ℝ) :
    lik (-x) (d-G) = lik (G-x) d * Real.exp (G*(x-G/2)) := by
  unfold lik
  rw [←Real.exp_add];congr 1;ring
end Debit.Late

namespace Debit.Late.Long
open Parameters Trace
variable {p : Parameters} {T h : ℝ → ℝ} {r a c x μ z : ℝ}

variable (L : Long p T h r a c μ)
include L

theorem prev_mass (x : ℝ) :
    (∫ y in Ioc r a, lik (-x) (T y-μ) ∂p.source) =
      prior p L.g r a (μ-intervalMean p L.g r a) x := by
  let M := intervalMean p L.g r a
  let G := μ-M
  have hh (y : ℝ) : lik (-x) (T y-μ) = lik (G-x) (T y-M)*Real.exp (G*(x-G/2)) := by
    rw [←factor_shift,show T y-M-G = T y-μ by unfold G;ring]
  simp_rw [hh]
  rw [integral_mul_const]
  rw [show (∫ y in Ioc r a, lik (G-x) (T y-M) ∂p.source) =
      Source.mass p r a * den p L.g r a (G-x) from integral_lik _ L.first L.keep _]
  rfl

theorem prefix_lower (x : ℝ) :
    (7.57-delta x)*prior p L.g r a (μ-intervalMean p L.g r a) x ≤
      ∫ y in Iic a, term μ (-x) (delta x) (T y) ∂p.source := by
  let k := fun y => term μ (-x) (delta x) (T y)
  have hi : Integrable k p.source := (term_formula L.policy.adm.sig _ _ _).1
  have hl : Disjoint (Iic r) (Ioc r a) :=
    disjoint_left.mpr fun _ hx hy => not_lt.mpr hx hy.1
  have hn : ∀ᵐ y ∂p.source, y ≠ a := by simp [ae_iff]
  rw [←L.prev_mass,←integral_const_mul,←Iic_union_Ioc_eq_Iic L.first.le,
    setIntegral_union hl measurableSet_Ioc hi.integrableOn hi.integrableOn]
  refine le_add_of_nonneg_of_le ?_ ?_
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    change 0 ≤ term μ (-x) (delta x) (T y)
    rw [weight_eq,show T y-μ = -(μ-T y) by ring]
    exact earlier_cap (L.below (lt_of_le_of_lt hy L.first))
  apply integral_mono_ae ((lik_integrable p L.policy.adm.sig μ (-x)).const_mul _).integrableOn
    hi.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hn] with y hy hy'
  change (7.57-delta x)*lik (-x) (T y-μ) ≤ term μ (-x) (delta x) (T y)
  rw [weight_eq]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right (L.below (lt_of_le_of_ne hy.2 hy')) _)
    (Real.exp_pos _).le

theorem current_lower (hx : 0 ≤ x) :
    (-0.0004-delta x)*current p L.f a c x ≤
      ∫ y in Ioc a c, term μ (-x) (delta x) (T y) ∂p.source := by
  have hi := lik_integrable p L.policy.adm.sig μ (-x)
  have hh := moment_integrable p L.policy.adm.sig μ (-x)
  have he (y : ℝ) : term μ (-x) (delta x) (T y) =
      -delta x*lik (-x) (T y-μ) - (T y-μ)*lik (-x) (T y-μ) := by
    rw [weight_eq];ring
  have hw := integral_lik p L.next L.full (-x)
  have hw' := integral_num p L.next L.full (-x)
  rw [L.mean] at hw hw'
  simp_rw [he]
  rw [integral_sub (hi.const_mul _).integrableOn hh.integrableOn,integral_const_mul,hw,hw',current]
  have hv := var_small L.scale L.start.1 L.next L.outward
  have hd : 0 < den p L.f a c (-x) := by
    linarith only [den_lower p L.next L.outward (-x),hv]
  have hm := (div_le_iff₀ hd).mp (earlier_mean L.scale L.start.1 L.next L.outward L.length hx)
  linarith only [mul_le_mul_of_nonneg_left hm (Source.pos p L.next).le]

end Debit.Late.Long

namespace Debit.Late.Long
open Trace Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {r a c x μ z : ℝ}

variable (L : Long p T h r a c μ)
include L

theorem suffix_lower (hx : 0 ≤ x) :
    -adverse x * current p L.f a c x ≤
      ∫ y in Ioi c, term μ (-x) (delta x) (T y) ∂p.source := by
  have hh := (div_le_iff₀ (Source.pos p L.next)).mp
    (L.opposing (by linarith only [hx] : -x ≤ 1.65))
  rw [show (4.2:ℝ)*(-x-1.65) = -4.2*(x+1.65) by ring] at hh
  refine le_trans (b:= -(1+8.65/4.2)*(∫ y in Ioi c, opp T μ (-x) y ∂p.source)) ?_ ?_
  · have hg := mul_le_mul_of_nonneg_left (current_bound L.scale L.start.1 L.next L.outward x)
      (adverse_pos x).le
    unfold adverse at hg ⊢
    linarith only [hg,hh]
  rw [←integral_const_mul]
  apply setIntegral_mono_on ((moment_integrable p L.policy.adm.sig μ (-x)).const_mul _).integrableOn
    (term_formula L.policy.adm.sig _ _ _).1.integrableOn measurableSet_Ioi
  intro y hy
  rw [weight_eq,show μ-T y = -(T y-μ) by ring]
  exact later_cap (L.above hy)

theorem obs_floor (hx : x ∈ Icc (0:ℝ) 6) :
    previous x-0.0004-adverse x ≤ μ-h (μ-x) := by
  obtain ⟨ha,hb,ho⟩ := odds L.scale L.fourth L.start.1 L.next L.outward L.inward
    L.length hx L.gap
  rw [le_sub_comm,sub_eq_add_neg μ x]
  apply (nonneg_int L.policy).mp
  rw [split_int (term_formula L.policy.adm.sig _ _ _).1 L.next]
  change 0 ≤ (∫ y in Iic a, term μ (-x) (delta x) (T y) ∂p.source) +
    (∫ y in Ioc a c, term μ (-x) (delta x) (T y) ∂p.source) +
    (∫ y in Ioi c, term μ (-x) (delta x) (T y) ∂p.source)
  linarith only [pair_lower ha hb ho,L.prefix_lower x,L.current_lower hx.1,L.suffix_lower hx.1]

theorem risk_floor : (∫ z in (0:ℝ)..6, lowerRisk z) ≤ R h μ :=
  Late.risk L.policy fun _ hx => L.obs_floor hx

theorem charge (hμ : μ ≤ 36) : 0.8738 < minimum (p.k^2) (R h) 40.81 := by
  have hh := L.risk_floor
  rw [←L.mean] at hμ hh
  exact alpha_cost L.policy L.scale L.cost L.outward L.full L.start L.finish hμ hh

theorem old_score (hμ : μ ≤ 36) :
    0.659 < (∫ x in Ioi 40.81, Remote.score p T h x ∂p.source) / Q p 40.81 := by
  obtain ⟨hl,hu⟩ := old L.policy L.scale L.cost (L.charge hμ).le
  exact hl.trans_le hu

end Debit.Late.Long

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22FifthStart.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late.Fifth
open Wide13
variable {θ t z : ℝ}

def empirical (alt : Bool) := cells (if alt then 10 else 2)
def first (alt : Bool) (θ : ℝ) := trial (empirical alt) (argument θ) (anchor alt)
def span (alt : Bool) (θ : ℝ) := stop alt θ-nominal alt θ
def chart (alt : Bool) (θ x : ℝ) := 2*(x-nominal alt θ)/span alt θ-1
def poly (alt : Bool) (θ x : ℝ) :=
  if alt then trial (empirical true) (argument θ) (chart true θ x)
  else -trial (empirical false) (argument θ) (-chart false θ x)

theorem arg (h : |θ-phase| ≤ 0.00026) : |argument θ| ≤ 0.75 := by
  change |(θ-phase)/0.16| ≤ 0.75
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
  linarith only [h]

theorem speed (alt : Bool) (h : |θ-phase| ≤ 0.00026) :
    |deriv (first alt) θ| < 1.39 := by
  have hc : acceptable phaseB 25 4 0 139 (collapse alt (empirical alt)) = true := by
    cases alt <;> decide +kernel
  have ht : |argument θ| ≤ phaseB.value := (arg h).trans (by norm_num [phaseB,Axis.value])
  have hh := speed_limit (by decide) (by norm_num [phaseB,Axis.value]) ht (by decide) hc
  have he := physical_speed (rate θ) hh
  rw [show first alt = fun x => curve (collapse alt (empirical alt)) (argument x) from
    funext fun _ => anchor_value _ _ _]
  norm_num at he
  linarith only [he]

theorem shift (alt : Bool) (h : |θ-phase| ≤ 0.00026) :
    |first alt θ-first alt phase| ≤ 1.39*|θ-phase| := by
  have hp : phase ∈ Icc (phase-0.00026) (phase+0.00026) := ⟨by linarith,by linarith⟩
  have hθ : θ ∈ Icc (phase-0.00026) (phase+0.00026) :=
    ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩
  refine unit_drift hp hθ ?_ (fun x hx => speed alt (abs_le.mpr
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩))
  rw [show first alt = fun x => curve (collapse alt (empirical alt)) (argument x) from
    funext fun _ => anchor_value _ _ _]
  exact curve_diff _ rate

theorem values : -first false phase < 27.7964 ∧ first true phase < 27.7964 := by
  have h₁ : Align.val 0 (collapse false (empirical false)) = -22237009732933814810400 := by
    decide +kernel
  have h₂ : Align.val 0 (collapse true (empirical true)) = 22237009732933936328800 := by
    decide +kernel
  simp only [first,anchor_value,Align.arguments.1,curve,Align.zero_curve,h₁,h₂]
  norm_num [ordinate,scale]

theorem start_upper (alt : Bool) (hθ : |θ-phase| ≤ 0.00026) :
    poly alt θ (nominal alt θ) ≤ 27.7964+1.39*0.00026 := by
  have hs := abs_le.mp (shift alt hθ)
  have he : poly alt θ (nominal alt θ) = if alt then first true θ else -first false θ := by
    cases alt <;> simp [poly,chart,first,anchor]
  rw [he]
  cases alt <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    linarith only [values.1,values.2,hs.1,hs.2,hθ]
end Debit.Late.Fifth

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22RowFifthMean.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late.Fifth
open Wide13
variable {θ t z : ℝ} {k : ℕ} {C : Polynomial}
def zaxis : Axis := ⟨26,25,10⟩
def fee (k : ℕ) : Polynomial → ℕ
  | [] => 0
  | c::C => k*k*zaxis.weight k*summed phaseB Int.natAbs 0 c + fee (k+1) C

theorem grad_bound (ht : |t| ≤ 1) (hz : |z| ≤ zaxis.value)
    (hc : ∀ c ∈ C, c.length ≤ 21) (hn : C.length+k ≤ 11) :
    |grad t z k C| ≤ (fee k C:ℝ)/((zaxis.scale*(phaseB.scale*scale):ℕ):ℝ) := by
  induction C generalizing k with
  | nil => simp [grad,fee]
  | cons c C ih =>
    simp only [List.length_cons] at hn
    rw [grad,fee,Nat.cast_add,add_div]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) (by omega))
    have ha : 1 ≤ zaxis.value := by norm_num [zaxis,Axis.value]
    have hi := Axis.bound (by decide : 0 < zaxis.d) ha (x:=zaxis.value)
      (by rw [abs_of_nonneg (zero_le_one.trans ha)]) (k:=k)
      (show k ≤ 10 by omega)
    rw [abs_of_nonneg (zero_le_one.trans (cheb_progress ha k).1)] at hi
    have hu := (aux_major ha hz k).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k))
    have hv : |curve c t| ≤ (summed phaseB Int.natAbs 0 c:ℝ)/((phaseB.scale*scale:ℕ):ℝ) :=
      evaluate_bound (by decide) (by norm_num [phaseB,Axis.value])
        (by simpa [phaseB,Axis.value] using ht) (fun x _ => ordinate_le x) (hc _ List.mem_cons_self)
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k))
      hv (abs_nonneg _) (by positivity)).trans_eq
    push_cast
    ring


theorem slope (alt : Bool) (ht : |t| ≤ 1) (hz : |z| ≤ zaxis.value) :
    |grad t z 0 (empirical alt)| ≤ 0.14 := by
  have hc : (empirical alt).length+0 ≤ 11 ∧
      ((empirical alt).all (fun c => c.length ≤ 21)) = true ∧
      100*fee 0 (empirical alt) ≤ 14*(zaxis.scale*(phaseB.scale*scale)) := by
    cases alt <;> decide +kernel
  obtain ⟨hn,hh,hf⟩ := hc
  rw [List.all_eq_true] at hh
  apply (grad_bound ht hz (fun x hx => of_decide_eq_true (hh x hx)) hn).trans
  rw [div_le_iff₀ (by norm_num [zaxis,phaseB,scale,Axis.scale])]
  have hi := (Nat.cast_le (α:=ℝ)).mpr hf
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat] at hi
  linarith only [hi]

theorem span_lower (alt : Bool) (h : |θ-phase| ≤ 0.00026) :
    6.58 < span alt θ := by
  cases alt
  · change 6.58 < -location 2 (argument θ) - -location 3 (argument θ)
    have hh : 6.58 < location 3 (argument θ)-location 2 (argument θ) :=
      nominal_width (arg h) 2
    linarith only [hh]
  exact nominal_width (arg h) 10

theorem chart_deriv (alt : Bool) (θ x : ℝ) :
    HasDerivAt (chart alt θ) (2/span alt θ) x := by
  refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).sub_const (nominal alt θ)).const_mul 2).div_const
    (span alt θ)).sub_const 1) (Eq.symm ?_)
  ring

theorem poly_deriv (alt : Bool) (θ x : ℝ) :
    HasDerivAt (poly alt θ) (grad (argument θ) (if alt then chart alt θ x else -chart alt θ x)
      0 (empirical alt) * (2/span alt θ)) x := by
  cases alt
  · have h := ((Debit.diff (argument θ) (-chart false θ x) 0 (empirical false)).comp x
      (chart_deriv false θ x).neg).neg
    rw [mul_neg,neg_neg] at h
    exact h
  exact (Debit.diff (argument θ) (chart true θ x) 0 (empirical true)).comp x (chart_deriv true θ x)
end Debit.Late.Fifth

namespace Debit.Late.Fifth
open Wide13
variable {θ r a : ℝ}

theorem cut_d : location 2 0 = -25577677512590724224800/800000000000000000000 ∧
    location 3 0 = -19335072991225376508000/800000000000000000000 ∧
    location 10 0 = 19335072991225487465600/800000000000000000000 ∧
    location 11 0 = 25577677512590866040800/800000000000000000000 := by
  have h₂ : Align.val 0 (cuts 2) = -25577677512590724224800 := by decide +kernel
  have h₃ : Align.val 0 (cuts 3) = -19335072991225376508000 := by decide +kernel
  have h₄ : Align.val 0 (cuts 10) = 19335072991225487465600 := by decide +kernel
  have h₅ : Align.val 0 (cuts 11) = 25577677512590866040800 := by decide +kernel
  simp only [location,curve,Align.zero_curve,h₂,h₃,h₄,h₅]
  norm_num [ordinate,scale]

theorem cut_range (alt : Bool) (h : |θ-phase| ≤ 0.00026) :
    |nominal alt θ-24.16884124| < 0.0004 ∧ |stop alt θ-31.9721| < 0.00038 := by
  have hh (j : Fin 14) := (Align.movement h j 0).2.2.1
  obtain ⟨h₂,h₃,h₄,h₅⟩ := cut_d
  cases alt
  · have hc := hh 3
    have hs := hh 2
    rw [Align.arguments.1,h₃] at hc
    rw [Align.arguments.1,h₂] at hs
    simp only [nominal,stop,Bool.false_eq_true,if_false,abs_lt]
    constructor <;> constructor <;> linarith only [h,(abs_le.mp hs).1,(abs_le.mp hs).2,
      (abs_le.mp hc).1,(abs_le.mp hc).2]
  have hc := hh 10
  have hs := hh 11
  rw [Align.arguments.1,h₄] at hc
  rw [Align.arguments.1,h₅] at hs
  simp only [nominal,stop,if_true,abs_lt]
  constructor <;> constructor <;> linarith only [h,(abs_le.mp hs).1,(abs_le.mp hs).2,
    (abs_le.mp hc).1,(abs_le.mp hc).2]

theorem displaced (alt : Bool) (h : |θ-phase| ≤ 0.00026)
    (hr : |r-nominal alt θ| ≤ 0.00075) (ha : |a-stop alt θ| ≤ 0.0615) :
    r ∈ Icc (24.167:ℝ) 24.17 ∧ a ∈ Icc (31.90:ℝ) 32.04 := by
  obtain ⟨hc,hd⟩ := cut_range alt h
  constructor
  · constructor <;> linarith only [(abs_le.mp hr).1,(abs_le.mp hr).2,
      (abs_lt.mp hc).1,(abs_lt.mp hc).2]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_lt.mp hd).1,(abs_lt.mp hd).2]
end Debit.Late.Fifth

namespace Debit.Late.Fifth
open Wide13
variable {θ x r : ℝ}

theorem span_pos (alt : Bool) (h : |θ-phase| ≤ 0.00026) :
    0 < span alt θ := lt_trans (by norm_num) (span_lower alt h)

theorem chart_range (alt : Bool) (h : |θ-phase| ≤ 0.00026)
    (hx : x ∈ Icc (24.167:ℝ) 32.04) : |chart alt θ x| ≤ zaxis.value := by
  obtain ⟨hc,hd⟩ := cut_range alt h
  rw [chart,abs_le,show zaxis.value = 1.04 by norm_num [zaxis,Axis.value],
    le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ (span_pos alt h),div_le_iff₀ (span_pos alt h)]
  unfold span
  constructor <;> linarith only [hx.1,hx.2,(abs_lt.mp hc).1,(abs_lt.mp hc).2,
    (abs_lt.mp hd).1,(abs_lt.mp hd).2]

theorem slope_bound (alt : Bool) (h : |θ-phase| ≤ 0.00026)
    (hx : x ∈ Icc (24.167:ℝ) 32.04) :
    |deriv (poly alt θ) x| < 0.045 := by
  have hz : |if alt then chart alt θ x else -chart alt θ x| ≤ zaxis.value := by
    split
    · exact chart_range alt h hx
    rw [abs_neg]
    exact chart_range alt h hx
  have hh := slope alt ((arg h).trans (by norm_num)) hz
  have hm := span_pos alt h
  rw [(poly_deriv alt θ x).deriv,abs_mul,abs_of_pos (by positivity : 0 < 2/span alt θ),
    ←mul_div_assoc,div_lt_iff₀ hm]
  linarith only [span_lower alt h,hh]

theorem drift_bound (alt : Bool) (h : |θ-phase| ≤ 0.00026)
    (hx : x ∈ Icc (24.167:ℝ) 32.04) (hr : r ≤ x) (hd : |r-nominal alt θ| ≤ 0.001) :
    poly alt θ x ≤ 27.7964+1.39*0.00026+0.045*(0.001+(x-r)) := by
  have hc := (cut_range alt h).1
  have hn : nominal alt θ ∈ Icc (24.167:ℝ) 32.04 := by
    constructor <;> linarith only [(abs_lt.mp hc).1,(abs_lt.mp hc).2]
  have he := unit_drift hn hx (f:=poly alt θ) (fun y =>
    (poly_deriv alt θ y).differentiableAt) (fun _ hy => slope_bound alt h hy)
  have hw := abs_sub_le x r (nominal alt θ)
  rw [abs_of_nonneg (sub_nonneg.mpr hr)] at hw
  linarith only [hw,hd,start_upper alt h,(abs_le.mp he).2]
end Debit.Late.Fifth

namespace Debit.Late
open Parameters Rows
variable {p : Parameters} {T h : ℝ → ℝ} {r a c μ θ : ℝ}

theorem mass_fifth (hp : p.σ = 5) (hr : r ≤ 24.17) (ha : 31.90 ≤ a) :
    6.6e-7 ≤ Source.mass p r a := by
  have h₁ := (area_bound (x:=31900) (a:=6266570685467766888012777)
    (b:=6266570685467766888012781) (by decide +kernel)).1
  have h₂ := (area_bound (x:=24170) (a:=6266562300866574570039772)
    (b:=6266562300866574570039776) (by decide +kernel)).2
  rw [show coord 31900 = 31.90 by norm_num [coord]] at h₁
  rw [show coord 24170 = 24.17 by norm_num [coord]] at h₂
  push_cast at h₁ h₂
  have hs : 8300000000000000000 ≤ scaled a-scaled r := by
    linarith only [h₁,h₂,scaled_mono hr,scaled_mono ha]
  have hh := cell_mass hp (by linarith only [hr,ha] : r ≤ a)
  rw [cellLaw,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at hh
  unfold Source.mass Measure.real
  rw [hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (massUnit_pos p).le)
  rw [massUnit,dens_eq hp,unitsH]
  have h := Gap.Lift.normal_low
  norm_num at h ⊢
  linarith only [h]

theorem mean_error {f : ℝ → ℝ} (hp : p.σ = 5) (hr : r ≤ 24.17) (ha : 31.90 ≤ a)
    (hi : IntegrableOn (fun x => f x^2) (Ioc r a) p.source)
    (he : (∫ x in Ioc r a, f x^2 ∂p.source) ≤ (9.6e-7+2.8*6.14e-7)^2) :
    (∫ x in Ioc r a, |f x| ∂p.source) / Source.mass p r a < 0.0035 := by
  have hh : (∫ x in Ioc r a, |f x| ∂p.source) ≤
      ∫ x in Ioc r a, (f x^2+0.0035^2)/(2*0.0035) ∂p.source := by
    apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      ((hi.add (integrable_const _)).div_const _)
    filter_upwards with x
    change |f x| ≤ (f x^2+0.0035^2)/(2*0.0035)
    rw [le_div_iff₀ (by norm_num)]
    linarith only [sq_nonneg (|f x|-0.0035),sq_abs (f x)]
  rw [integral_div,integral_add hi (integrable_const _),setIntegral_const,smul_eq_mul] at hh
  rw [div_lt_iff₀ (Source.pos _ (by linarith only [hr,ha]))]
  have hm := mass_fifth hp hr ha
  unfold Source.mass at hm ⊢
  rw [le_div_iff₀ (by norm_num)] at hh
  linarith only [hm,hh,he]

def fifthError (p : Parameters) (T : ℝ → ℝ) (alt : Bool) (r a θ : ℝ) :=
  ∫ x in Ioc r a, (T x-Fifth.poly alt θ x)^2 ∂p.source

theorem Long.fifth_mean (L : Long p T h r a c μ) (alt : Bool)
    (hθ : |θ-phase| ≤ 0.00026) (hd : |r-Fifth.nominal alt θ| ≤ 0.001)
    (he : fifthError p T alt r a θ ≤ (9.6e-7+2.8*6.14e-7)^2) :
    intervalMean p L.g r a ≤ 27.7964+1.39*0.00026+0.045*(0.001+25/24.167)+0.0035 ∧
      μ < 36 := by
  let P := Fifth.poly alt θ
  let E := fun x => T x-P x
  let K : ℝ := 27.7964+1.39*0.00026+0.045*0.001
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun x =>
    (Fifth.poly_deriv alt θ x).continuousAt
  have hi : IntegrableOn (fun x => P x^2) (Ioc r a) p.source :=
    (hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ht := L.policy.adm.sig
  have h₂ := (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mpr
    (signal_moment p.source_moment.1 L.policy.adm).1
  have hm : MemLp E 2 (p.source.restrict (Ioc r a)) :=
    (h₂.restrict _).sub ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hi)
  have h₃ := mean_error L.scale L.fourth.2 L.start.1 hm.integrable_sq he
  rw [div_lt_iff₀ (Source.pos _ L.first)] at h₃
  have h₄ : (∫ x in Ioc r a, L.g x ∂p.source) ≤
      ∫ x in Ioc r a, (K+0.045*(x-r))+|E x| ∂p.source := by
    apply integral_mono_ae (L.inward.integrable p)
      (((integrable_const _).add ((excess_integrable p r a).const_mul _)).add
        (hm.integrable (by norm_num)).abs)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_branch p L.keep] with x hx hx'
    change L.g x ≤ K+0.045*(x-r)+|E x|
    have hh := Fifth.drift_bound alt hθ ⟨L.fourth.1.trans hx.1.le,hx.2.trans L.start.2⟩ hx.1.le hd
    have hn : T x-P x ≤ |E x| := le_abs_self _
    unfold P at hn
    unfold K
    linarith only [hh,hn,hx']
  have hK : IntegrableOn (fun x => K+0.045*(x-r)) (Ioc r a) p.source :=
    (integrable_const _).add ((excess_integrable p r a).const_mul _)
  rw [integral_add hK
      (hm.integrable (by norm_num)).abs,
    integral_add (integrable_const _) ((excess_integrable p r a).const_mul _),
    integral_const_mul,setIntegral_const,smul_eq_mul,(Source.normalized p L.first).1] at h₄
  have h₅ : Source.mean p r a ≤ 25/24.167 := (Source.range L.scale
    (by linarith only [L.fourth.1]) L.first).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) L.fourth.1)
  have h₆ := mul_le_mul_of_nonneg_right h₅ (Source.pos p L.first).le
  suffices hb : intervalMean p L.g r a ≤ 27.7964+1.39*0.00026+0.045*(0.001+25/24.167)+0.0035 by
    exact ⟨hb,by linarith only [hb,L.gap.2]⟩
  rw [intervalMean,div_le_iff₀ (interval_mass_pos _ L.first)]
  unfold K at h₄
  unfold Source.mass at h₃ h₄ h₆
  linarith only [h₃,h₄,h₆]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22Switch.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late.Long
open Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {r a c μ : ℝ}

theorem trial (L : Long p T h r a c μ) (ho : p.optimum ≤ 0.167) (hμ : μ ≤ 36) :
    let S := modified T (μ+8.87)
    J p.source (p.k^2) S (post (p.source.map S)) <
      J (sourcePrefix p) (p.k^2) T h + 0.656*Q p 40.81 := by
  intro S
  have hh := merge_integral L.policy L.pre (far_int p) (near_int p)
    (L.far_upper ho hμ) L.near
  apply lt_of_le_of_lt hh
  rw [L.cost]
  exact new_score L.scale L.μlow hμ (near_total p) (far_cost L.scale).le

theorem impossible (L : Long p T h r a c μ) (ho : p.optimum ≤ 0.167) (hμ : μ ≤ 36) : False := by
  have hh : p.optimum < J (sourcePrefix p) (p.k^2) T h + 0.656*Q p 40.81 :=
    lt_of_le_of_lt (cost_lower p.Kpos (modified_adm L.policy (μ+8.87))) (L.trial ho hμ)
  have hu := (lt_div_iff₀ (Q_pos _ _)).mp (L.old_score hμ)
  linarith only [prefix_cost L.policy,hh,hu,Q_pos p 40.81]
end Debit.Late.Long

namespace Debit.Late
open Parameters
variable {p : Parameters} {T h f g : ℝ → ℝ} {r a c μ θ : ℝ}

theorem switch_lt (ht : Remote.Policy p T h) (hp : p.σ = 5) (hk : p.k^2 = 0.04)
    (ho : p.optimum ≤ 0.167)
    (alt : Bool) (hθ : |θ-phase| ≤ 0.00026)
    (hr : |r-Fifth.nominal alt θ| ≤ 0.00075) (ha : |a-Fifth.stop alt θ| ≤ 0.0615)
    (he : fifthError p T alt r a θ ≤ (9.6e-7+2.8*6.14e-7)^2)
    (hf : Branch f a c) (hg : Branch g r a)
    (h₁ : EqOn T g (Ioo r a)) (h₂ : EqOn T f (Ioo a c))
    (hμ : intervalMean p f a c = μ)
    (hgap : μ-intervalMean p g r a ∈ Icc (7.99:ℝ) 8.153)
    (hoff : μ-a ∈ Icc (3.819:ℝ) 4.029)
    (hcenter : ∃ b ∈ Ioo a c, f b = b ∧ c-b ≤ 5.75)
    (hjump : ∀ x > c, 4.2 ≤ T x-f c) (hrisk : R h μ ≤ 0.30) : c < 40.81 := by
  by_contra! hc
  obtain ⟨hr',ha'⟩ := Fifth.displaced alt hθ hr ha
  let L : Long p T h r a c μ :=
    ⟨f,g,ht,hp,hk,hr',ha',hc,hf,hg,h₁,h₂,hμ,hgap,hoff,hcenter,hjump,hrisk⟩
  exact L.impossible ho (L.fifth_mean alt hθ (hr.trans (by norm_num)) he).2.le
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZWideLimits.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen Late
variable {p : Parameters} {θ w : ℝ} {c : Cut → ℝ}

theorem fourth_item (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (alt : Bool) (w : ℝ) :
    0.017*dens p (if alt then Fifth.nominal alt θ else -Fifth.nominal alt θ) *
      (fourth alt c-Fifth.nominal alt θ)^2 ≤ effort p θ c w := by
  cases alt
  · change 0.017*dens p (- -refcut θ 3)*(-c 3- -refcut θ 3)^2 ≤ _
    rw [neg_neg,neg_sub_neg,show refcut θ 3-c 3 = -(c 3-refcut θ 3) by ring,neg_sq]
    exact item p θ c 2 w
  exact item p θ c 8 w

theorem fifth_item (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (alt : Bool) (w : ℝ) :
    0.017*dens p (if alt then Fifth.stop alt θ else -Fifth.stop alt θ) *
      (previous alt c-Fifth.stop alt θ)^2 ≤ effort p θ c w := by
  cases alt
  · change 0.017*dens p (- -refcut θ 2)*(-c 2- -refcut θ 2)^2 ≤ _
    rw [neg_neg,neg_sub_neg,show refcut θ 2-c 2 = -(c 2-refcut θ 2) by ring,neg_sq]
    exact item p θ c 1 w
  exact item p θ c 9 w

theorem tight (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (he : effort p θ c w < 5.928e-15) (alt : Bool) :
    |fourth alt c-Fifth.nominal alt θ| ≤ 0.00075 ∧
      |previous alt c-Fifth.stop alt θ| ≤ 0.0615 := by
  obtain ⟨h₁,h₂⟩ := Fifth.cut_range alt hθ
  have h₃ : |if alt then Fifth.nominal alt θ else -Fifth.nominal alt θ| ≤ 24.25 := by
    split <;> rw [abs_le] <;> constructor <;> linarith only [(abs_lt.mp h₁).1,(abs_lt.mp h₁).2]
  have h₄ : |if alt then Fifth.stop alt θ else -Fifth.stop alt θ| ≤ 32 := by
    split <;> rw [abs_le] <;> constructor <;> linarith only [(abs_lt.mp h₂).1,(abs_lt.mp h₂).2]
  exact ⟨(move2425 hp h₃ (fourth_item p θ c alt w) he).le,
    (move32 hp h₄ (fifth_item p θ c alt w) he).le⟩

theorem actual_location (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (he : effort p θ c w < 5.928e-15) (alt : Bool) :
    fourth alt c ∈ Icc (24.167:ℝ) 24.17 ∧ previous alt c ∈ Icc (31.90:ℝ) 32.04 :=
  Fifth.displaced alt hθ (tight hp hθ he alt).1 (tight hp hθ he alt).2

end Debit.Fill.WideLift

end Wits.Gaussian.V14.Outer

end
end

-- V14OuterE22ZWideFifth.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill.WideLift
open Central Parameters Rows Rows.Thirteen Wide13 Late
variable {p : Parameters} {T S h g : ℝ → ℝ} {θ x : ℝ} {c : Cut → ℝ}

def increment (alt : Bool) (θ : ℝ) (c : Cut → ℝ) :=
  if alt then shift c (refcut θ) 10 else -shift c (refcut θ) 2

theorem left_chart (hθ : |θ-phase| ≤ 0.00026) (x : ℝ) :
    2*(-x-refcut θ 2)/(refcut θ 3-refcut θ 2)-1 = -Fifth.chart false θ x := by
  have hs := Fifth.span_pos false hθ
  change 0 < -refcut θ 2- -refcut θ 3 at hs
  rw [neg_sub_neg] at hs
  change _ = -(2*(x- -refcut θ 3)/(-refcut θ 2- -refcut θ 3)-1)
  rw [neg_sub_neg]
  field_simp
  ring

theorem actual (hθ : |θ-phase| ≤ 0.00026) (hc : Cuts c)
    (alt : Bool) (hx : x ∈ Ioo (fourth alt c) (previous alt c)) :
    orient alt (signal θ c) x = Fifth.poly alt θ x + increment alt θ c := by
  cases alt
  · change x ∈ Ioo (-c 3) (-c 2) at hx
    have he : -x ∈ Ioc (c 2) (c 3) := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    change -piecewise cells (argument θ) (refcut θ) c (-x) =
      Fifth.poly false θ x + -shift c (refcut θ) 2
    rw [piecewise_eq hc (i:=2) he,neg_add]
    change -trial (cells 2) (argument θ) (2*(-x-refcut θ 2)/(refcut θ 3-refcut θ 2)-1) + _ = _
    rw [left_chart hθ]
    rfl
  have he : x ∈ Ioc (c 10) (c 11) := ⟨hx.1,hx.2.le⟩
  change piecewise cells (argument θ) (refcut θ) c x =
    Fifth.poly true θ x + shift c (refcut θ) 10
  rw [piecewise_eq hc (i:=10) he]
  rfl

theorem sample_shift (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026) (hc : Cuts c) (alt : Bool) :
    (∫ _ in Ioc (fourth alt c) (previous alt c), (increment alt θ c)^2 ∂p.source) ≤
      (2.8*V p θ c)^2 := by
  cases alt
  · letI : NullSingletonClass p.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
      p.Vpos (measure_singleton z)⟩
    refine le_trans (le_of_eq ?_) (price_each hp hθ hc 2)
    change (∫ _ in Ioc (-c 3) (-c 2), (-shift c (refcut θ) 2)^2 ∂p.source) =
      ∫ _ in Ioc (c 2) (c 3), (shift c (refcut θ) 2)^2 ∂p.source
    simp_rw [neg_sq]
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      setIntegral_congr_set (μ:=p.source) (s:=Ioc (c 2) (c 3)) Ioo_ae_eq_Ioc.symm]
    have he : p.source.map (fun x => -x) = p.source := Remote.reflect_map _
    have hs : (fun x : ℝ => -x) ⁻¹' Ioo (c 2) (c 3) = Ioo (-c 3) (-c 2) := by
      ext x
      simp only [mem_preimage,mem_Ioo]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    have hh := setIntegral_map (μ:=p.source) (g:=fun x => -x)
      (s:=Ioo (c 2) (c 3)) (f:=fun _ => (shift c (refcut θ) 2)^2) measurableSet_Ioo
      aestronglyMeasurable_const measurable_neg.aemeasurable
    rw [he,hs] at hh
    exact hh.symm
  exact price_each hp hθ hc 10

theorem signal_lp (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :
    MemLp (signal θ c) 2 p.source := by
  unfold signal Rows.Thirteen.piecewise
  apply memLp_finsetSum
  intro i _
  apply (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr
  have hc : Continuous (fun x => localPoly cells (argument θ) (refcut θ) i x + shift c (refcut θ) i) := by
    apply Continuous.add _ continuous_const
    exact (Rows.Thirteen.trial_cont (cells i) (argument θ)).comp (show Continuous (fun x =>
      2*(x-refcut θ i.castSucc)/(refcut θ i.succ-refcut θ i.castSucc)-1) by fun_prop)
  exact (memLp_two_iff_integrable_sq hc.measurable.aestronglyMeasurable).mpr
    ((hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem fifth_observed (hθ : |θ-phase| ≤ 0.00026) (hc : Cuts c)
    (hs : Admissible (p.source.restrict (Icc (-49.4) 49.4)) S h)
    (alt : Bool) (ha : -49.4 ≤ fourth alt c) (hb : previous alt c ≤ 49.4)
    (he : EqOn (orient alt S) T (Ioo (fourth alt c) (previous alt c))) :
    (∫ x in Ioc (fourth alt c) (previous alt c),
      (T x-Fifth.poly alt θ x-increment alt θ c)^2 ∂p.source) ≤
        (norm p 49.4 (signal θ c) S)^2 := by
  have hi := (signal_moment p.source_moment.1.integrableOn hs).1
  have hh := (memLp_two_iff_integrable_sq hs.sig.aestronglyMeasurable).mpr hi
  have h₂ := (hh.sub ((signal_lp p θ c).restrict _)).integrable_sq
  refine le_trans (le_of_eq ?_) (orient_bound hs.sig (trial_measurable ..) h₂ alt ha hb)
  apply integral_congr_ae
  filter_upwards [cell_ae p (fourth alt c) (previous alt c)] with x hx
  change _ = (orient alt S x-orient alt (signal θ c) x)^2
  rw [he hx,actual hθ hc alt hx,sub_add_eq_sub_sub]

theorem fifth_error (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026) (hc : Cuts c)
    (hs : Admissible (p.source.restrict (Icc (-49.4) 49.4)) S h)
    (ht : Remote.Policy p T g) (alt : Bool) (ha : -49.4 ≤ fourth alt c) (hb : previous alt c ≤ 49.4)
    (he : EqOn (orient alt S) T (Ioo (fourth alt c) (previous alt c)))
    (hv : V p θ c ≤ 6.14e-7) (hw : |norm p 49.4 (signal θ c) S| ≤ 9.6e-7) :
    fifthError p T alt (fourth alt c) (previous alt c) θ ≤ (9.6e-7+2.8*6.14e-7)^2 := by
  let μ := p.source.restrict (Ioc (fourth alt c) (previous alt c))
  have h₁ := Real.sqrt_le_sqrt (fifth_observed hθ hc hs alt ha hb he)
  have h₂ := Real.sqrt_le_sqrt (sample_shift hp hθ hc alt)
  rw [Real.sqrt_sq_eq_abs] at h₁
  rw [Real.sqrt_sq (by unfold V;positivity)] at h₂
  have hi : MemLp T 2 μ := ((memLp_two_iff_integrable_sq ht.adm.sig.aestronglyMeasurable).mpr
    (signal_moment p.source_moment.1 ht.adm).1).restrict _
  have hm : Continuous (Fifth.poly alt θ) :=
    continuous_iff_continuousAt.mpr fun x => (Fifth.poly_deriv alt θ x).continuousAt
  have hn : MemLp (Fifth.poly alt θ) 2 μ := (memLp_two_iff_integrable_sq
    hm.aestronglyMeasurable).mpr ((hm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hu := Tail.rms_triangle (f:=fun x => T x-Fifth.poly alt θ x)
    (g:=fun _ => increment alt θ c) (h:=fun _ => 0)
      ((hi.sub hn).sub (memLp_const (increment alt θ c))) (by simp only [sub_zero];exact memLp_const _)
  simp only [sub_zero] at hu
  refine (Real.sqrt_le_iff.mp (show Real.sqrt (fifthError p T alt (fourth alt c)
    (previous alt c) θ) ≤ 9.6e-7+2.8*6.14e-7 from hu.trans
      (add_le_add (h₁.trans hw) (h₂.trans (mul_le_mul_of_nonneg_left hv (by norm_num)))))).2
end Debit.Fill.WideLift

end Wits.Gaussian.V14.Outer

end
end
