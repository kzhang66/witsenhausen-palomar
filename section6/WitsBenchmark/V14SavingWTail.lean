/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingWLeft_M
public import Wits.ResolutionMills

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem exp_twelve : exp (-(5^2/2)) ≤ 4/10^6 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (by linarith only [Real.exp_one_gt_d9] : 2.718 ≤ exp 1) 12
  rw [← Real.exp_nat_mul] at h
  have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have hh' : 1.64 ≤ exp 0.5 := by linarith only [hh]
  have hl := mul_le_mul h hh' (by norm_num) (Real.exp_pos _).le
  rw [←Real.exp_add] at hl
  rw [Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)]
  norm_num at hl ⊢
  linarith only [hl]

theorem tail_prob : (∫ z in Ioi (5:ℝ), φ 0 z) ≤ 2/10^6 ∧
    (∫ z in Iic (-5:ℝ), φ 0 z) ≤ 2/10^6 := by
  have h₁ := (Resolution.tail_integral 5 0).2
  have h₂ := (Resolution.tail_integral (-5) 0).2
  rw [sub_zero, integral_Ici_eq_integral_Ioi] at h₁
  rw [sub_zero, integral_Ici_eq_integral_Ioi,TableBound.Q_neg] at h₂
  have h₃ := integral_add_compl (measurableSet_Iic (a:=(-5:ℝ))) (integrable_gaussianPDFReal 0 1)
  rw [compl_Iic,integral_gaussianPDFReal_eq_one _ one_ne_zero,h₂] at h₃
  have h₄ := Resolution.tail_half (show (0:ℝ) ≤ 5 by norm_num)
  unfold φ
  constructor <;> linarith only [h₁,h₃,h₄,exp_twelve]

theorem side_integral {B : Set ℝ} {F : ℝ → ℝ} (hB : MeasurableSet B)
    (hi : Integrable (fun z => φ 0 z * F z)) (hs : ∀ z ∈ B, F z ≤ a)
    (ha : 0 ≤ a) (hb : (∫ z in B, φ 0 z) ≤ 2/10^6) :
    (∫ z in B, φ 0 z * F z) ≤ (2/10^6)*a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb ha)
  rw [←integral_mul_const]
  apply setIntegral_mono_on hi.integrableOn
    (((integrable_gaussianPDFReal 0 1).mul_const a).integrableOn) hB
  exact fun z hz => mul_le_mul_of_nonneg_left (hs z hz) (phi_pos _ _).le

theorem W_tail (hm : Antitone f) (hf : ∀ z, 0 < f z) (hg : 3.5 ≤ g)
    (ht : 0.025 ≤ t) (ht' : t ≤ 1) (hl : 1/16 < l)
    (h₀ : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (hb : f 5 ≤ 10.4*3.01*exp (-3.5*5.8)) :
    (∫ z, φ 0 z * charge f g l t z) <
    (∫ z in Ioc (-5:ℝ) 5, φ 0 z * charge f g l t z) + 1/10^6*t := by
  have ht₀ : 0 < t := by linarith
  have hi := charge_int hf hm ht₀ (by linarith : 0 < l) (by linarith : 0 < g)
  have h₁ := side_integral measurableSet_Iic hi (fun z hz => (left_charge ht₀ h₀ hl₁ hz f g).le)
    (by positivity) tail_prob.2
  have h₂ := side_integral measurableSet_Ioi hi
    (fun z hz => (right_charge hm hf hg ht ht' hl (mem_Ioi.mp hz).le hb).le)
    (by positivity) tail_prob.1
  have hd : Disjoint (Iic (-5:ℝ)) (Ioi 5) := disjoint_left.mpr
    (fun _ h g => not_lt_of_ge ((mem_Iic.mp h).trans (by norm_num)) (mem_Ioi.mp g))
  rw [← integral_add_compl (show MeasurableSet (Ioc (-5:ℝ) 5) from measurableSet_Ioc) hi,
    compl_Ioc,setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn]
  linarith only [h₁,h₂,ht₀]

end Wits.Gaussian.V14.Saving
