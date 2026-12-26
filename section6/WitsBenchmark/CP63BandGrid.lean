/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP61TailEnvelope_M
public import WitsBenchmark.CP60Switch

@[expose] public section

/-! A 300-interval upper sum for the middle part of the trial. The
denominators are bounded below with the integer exponential certificates. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Gap Parameters
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 8500000
set_option Elab.async false

def bandBell (j : ℕ) : ℤ := Gap.Lift.e (100*(j:ℤ)^2)
def bandExp (j : ℕ) : ℤ := Gap.Lift.e (100*797^2+200*797*(14-(j:ℤ)))
def bandDen (j : ℕ) : ℤ := 29125*unit+2*bandExp j
def bandNum (j : ℕ) : ℤ := 20*bandDen j+814*29125*unit
def bandCoeff (j : ℕ) : ℤ := 10^9*(bandDen j)^2*bandBell j
def bandRaw (j : ℕ) : ℤ := 399*(bandNum j)^2*(unit:ℤ)^2
def bandAtom (j : ℕ) : ℤ := bandRaw j/bandCoeff j + 1
def bandTest (j : ℕ) : Prop :=
  0 < bandDen j ∧ 0 < bandBell j ∧ bandRaw j ≤ bandCoeff j*bandAtom j

theorem bandTests : ∀ i : Fin 300, bandTest (150+i.val) := by
  unfold bandTest
  decide +kernel

theorem bandSum_test :
    (∑ i ∈ Finset.range 300, bandAtom (150+i)) ≤ 99634000000000 := by decide +kernel

variable {z : ℝ} {j : ℕ}

theorem band_core_upper (hc : bandTest j) (hz : -tick (j+1) ≤ z) :
    trialCore z ≤ (bandNum j:ℝ)/(100*bandDen j) := by
  have hu := unit_pos
  have hd : 0 < (bandDen j:ℝ) := by exact_mod_cast hc.1
  have he : (bandExp j:ℝ)/unit ≤ Real.exp (-(7.97*(-z-0.15)-7.97^2/2)) := by
    refine le_trans (Gap.Lift.down (100*797^2+200*797*(14-(j:ℤ)))) ?_
    apply Real.exp_le_exp.mpr
    unfold tick at hz
    push_cast at hz ⊢
    linarith only [hz]
  have hm : trialOdds z*(bandExp j:ℝ) ≤ 12500*1.165*unit := by
    rw [Real.exp_neg,div_le_iff₀ hu,mul_comm _ (unit:ℝ),←div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos _)] at he
    unfold trialOdds
    linarith only [he]
  have hh := trialOdds_pos z
  have hw : trialOdds z/(1+trialOdds z) ≤ 29125*unit/(bandDen j:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hd]
    unfold bandDen
    push_cast
    linarith only [hm]
  unfold trialCore bandNum
  push_cast
  rw [le_div_iff₀ (by positivity)]
  linarith only [(le_div_iff₀ hd).mp hw]

theorem band_bell_upper (hc : bandTest j) (hz : z ≤ -tick j) :
    gaussianPDFReal 0 1 z ≤ 0.399*unit/(bandBell j:ℝ) := by
  have hu := unit_pos
  have hd : 0 < (bandBell j:ℝ) := by exact_mod_cast hc.2.1
  have he : (bandBell j:ℝ)/unit ≤ Real.exp (z^2/2) := by
    refine le_trans (Gap.Lift.down (100*(j:ℤ)^2)) ?_
    apply Real.exp_le_exp.mpr
    have hh := pow_le_pow_left₀ (tick_nonneg j) (by linarith only [hz] : tick j ≤ -z) 2
    unfold tick at hh
    push_cast
    linarith only [hh]
  have hn : unitFactor ≤ 0.399 := Gap.Lift.normal_high.le.trans (by norm_num)
  rw [normalize,W,zero_sub,neg_sq,neg_div,Real.exp_neg,←div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) hd]
  linarith only [mul_le_mul_of_nonneg_right hn hd.le,(div_le_iff₀ hu).mp he]

theorem band_piece (hc : bandTest j) (hz : z ∈ Icc (-tick (j+1)) (-tick j)) :
    (trialCore z)^2*gaussianPDFReal 0 1 z ≤ 100*((bandAtom j:ℝ)/unit) := by
  have hu := unit_pos
  have hd : 0 < (bandDen j:ℝ) := by exact_mod_cast hc.1
  have hb : 0 < (bandBell j:ℝ) := by exact_mod_cast hc.2.1
  have hm := Int.cast_le (R:=ℝ) |>.mpr hc.2.2
  unfold bandRaw bandCoeff at hm
  push_cast at hm
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (trialCore_box z).1 (band_core_upper hc hz.1) 2)
    (band_bell_upper hc hz.2) (gaussianPDFReal_nonneg ..) (sq_nonneg _)) ?_
  rw [div_pow,div_mul_div_comm,←mul_div_assoc,div_le_div_iff₀ (by positivity) hu]
  linarith only [hm]

def bandLine (z : ℝ) := trialCore z ^2*gaussianPDFReal 0 1 z

theorem bandLine_cont : Continuous bandLine := by
  have hc := trialCore_cont
  unfold bandLine gaussianPDFReal
  fun_prop

theorem band_one (hc : bandTest j) :
    (∫ z in -tick (j+1)..-tick j, bandLine z) ≤ (bandAtom j:ℝ)/unit := by
  have hw : -tick j - -tick (j+1) = 1/100 := by unfold tick;push_cast;ring
  refine le_trans (b:=∫ _ in -tick (j+1)..-tick j, 100*((bandAtom j:ℝ)/unit))
    (intervalIntegral.integral_mono_on (by linarith only [hw])
      (bandLine_cont.intervalIntegrable _ _) intervalIntegrable_const
      (fun _ hz => band_piece hc hz)) ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,hw]
  exact le_of_eq (by ring)

theorem band_sum (n : ℕ) (hn : n ≤ 300) :
    (∫ z in -tick (150+n)..-tick 150, bandLine z) ≤
      ((∑ i ∈ Finset.range n, bandAtom (150+i) : ℤ):ℝ)/unit := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : bandTest (150+n) := bandTests ⟨n,by omega⟩
    rw [Finset.sum_range_succ,Nat.add_succ,←intervalIntegral.integral_add_adjacent_intervals
      (bandLine_cont.intervalIntegrable _ (-tick (150+n))) (bandLine_cont.intervalIntegrable _ _),
      Int.cast_add,add_div]
    rw [add_comm (∫ z in -tick (150+n+1)..-tick (150+n), bandLine z)]
    exact add_le_add (ih (by omega)) (band_one ht)

theorem band_total :
    (∫ z in Icc (-4.5:ℝ) (-1.5), trialCore z ^ 2 ∂noise) ≤ 0.099634 := by
  have he : (∫ z in Icc (-4.5:ℝ) (-1.5), trialCore z ^ 2 ∂noise) =
      ∫ z in -tick (150+300)..-tick 150, bandLine z := by
    rw [show -tick (150+300) = -4.5 by norm_num [tick],
      show -tick 150 = -1.5 by norm_num [tick],
      intervalIntegral.integral_of_le (by norm_num),Measure.restrict_congr_set (μ:=volume) Ioc_ae_eq_Icc,
      ←integral_indicator measurableSet_Icc,←integral_indicator measurableSet_Icc,
      noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
    apply integral_congr_ae
    filter_upwards with z
    simp only [indicator,smul_eq_mul,bandLine]
    split <;> ring
  rw [he]
  refine (band_sum 300 le_rfl).trans ?_
  refine (div_le_div_of_nonneg_right ((Int.cast_le (R:=ℝ)).mpr bandSum_test) unit_pos.le).trans ?_
  norm_num [unit]

theorem band_tail : TableBound.Q 4.5 ≤ 0.0000036 := by
  have hm := (mills_pair 4.5).1
  have he := exp_floor 20250000 24800000000000000000 (by decide +kernel)
  rw [show ((20250000:ℤ):ℝ)/2000000 = 4.5^2/2 by norm_num] at he
  push_cast at he
  have hh : TableBound.bell 4.5 ≤ 0.0000162 := by
    rw [show TableBound.bell 4.5 = unitFactor * W 4.5 0 from normalize 0 _,W,zero_sub,neg_sq,
      neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    unfold unitFactor
    linarith only [Gap.Lift.normal_high,he]
  linarith only [hm,hh]

theorem band_point (z : ℝ) :
    trialBand z ^ 2 ≤ 0.157^2 +
      (Icc (-4.5:ℝ) (-1.5)).indicator (fun z => trialCore z ^ 2) z +
      (Iic (-4.5:ℝ)).indicator (fun _ => (81:ℝ)) z +
      (Ici (4.5:ℝ)).indicator (fun _ => (81:ℝ)) z := by
  have hb := pow_le_pow_left₀ (trialBand_box z).1 (trialBand_box z).2 2
  have hm : 0 ≤ (Icc (-4.5:ℝ) (-1.5)).indicator (fun z => trialCore z ^ 2) z :=
    indicator_nonneg (fun _ _ => sq_nonneg _) z
  have hl : 0 ≤ (Iic (-4.5:ℝ)).indicator (fun _ => (81:ℝ)) z :=
    indicator_nonneg (fun _ _ => by norm_num) z
  have hr : 0 ≤ (Ici (4.5:ℝ)).indicator (fun _ => (81:ℝ)) z :=
    indicator_nonneg (fun _ _ => by norm_num) z
  rcases le_or_gt z (-4.5) with h|h
  · rw [indicator_of_mem (mem_Iic.mpr h)]
    linarith only [hb,hm,hr]
  rcases le_or_gt 4.5 z with h'|h'
  · rw [indicator_of_mem (mem_Ici.mpr h')]
    linarith only [hb,hm,hl]
  rw [trialBand,if_pos (show z ∈ Icc (-4.5:ℝ) 4.5 from ⟨h.le,h'.le⟩)]
  split
  next hz =>
    rw [indicator_of_mem (show z ∈ Icc (-4.5:ℝ) (-1.5) from ⟨h.le,hz⟩)]
    unfold trialCore
    linarith only [hl,hr]
  linarith only [hm,hl,hr]

theorem trialBand_upper : (∫ z, trialBand z ^ 2 ∂gaussianReal 0 1) ≤ 0.1264 := by
  have hi : Integrable (fun z => trialCore z ^2) noise := by
    exact (integrable_const (μ:=noise) ((8.34:ℝ)^2)).mono'
      ((trialCore_cont.pow 2).aestronglyMeasurable)
      (.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (trialCore_box z).1 (trialCore_box z).2 2)
  have hc := integrable_const (μ:=noise) ((0.157:ℝ)^2)
  have hm := hi.indicator (measurableSet_Icc (a:=(-4.5:ℝ)) (b:=-1.5))
  have hl := (integrable_const (μ:=noise) (81:ℝ)).indicator (measurableSet_Iic (a:=(-4.5:ℝ)))
  have hr := (integrable_const (μ:=noise) (81:ℝ)).indicator (measurableSet_Ici (a:=(4.5:ℝ)))
  have hp : Integrable (fun z => trialBand z ^2) noise := trialBand_integrable
  have he := integral_mono hp (((hc.add hm).add hl).add hr) band_point
  have hn : noise.map (fun x => -x) = noise := Remote.reflect_map _
  have hq : noise.real (Iic (-4.5)) = TableBound.Q 4.5 := by
    conv_lhs => rw [←hn]
    rw [Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic,
      show (fun x : ℝ => -x) ⁻¹' Iic (-4.5) = Ici 4.5 by ext;simp]
    rfl
  erw [integral_add ((hc.add hm).add hl) hr,integral_add (hc.add hm) hl,integral_add hc hm] at he
  rw [
    integral_const,probReal_univ,smul_eq_mul,one_mul,
    integral_indicator measurableSet_Icc,integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ici,setIntegral_const,setIntegral_const,smul_eq_mul,
    smul_eq_mul,hq,show noise.real (Ici 4.5) = TableBound.Q 4.5 from rfl] at he
  exact he.trans (by linarith only [band_tail,band_total])

end Wits.Gaussian.V14.Outer.Debit.Late

end
