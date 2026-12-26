/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInRayBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem far_score (hz : 7 ≤ |z|) (hv : |v| ≤ 2*|z|+18) (he : |η| ≤ 0.7) :
    -(20*|z|^3*bell z) ≤ η*bell z*(z*v^2-2*v) := by
  have hv' : |v| ≤ 5*|z| := by linarith only [hv,hz]
  have hh := box_mul he (triangle_sub (box_mul (le_refl |z|) (box_pow hv' 2))
    (box_mul (box_pos (by norm_num : (0:ℝ) ≤ 2)) hv'))
  have hb := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show (0:ℝ) ≤ 7 by norm_num) hz 2) (abs_nonneg z)
  have hl : -(20*|z|^3) ≤ η*(z*v^2-2*v) := by
    linarith only [(abs_le.mp hh).1,hb,hz]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ bell z from gaussianPDFReal_nonneg ..)]

theorem far_charge {c : Tune} (hc : regular c) (hz : 7 ≤ |z|) (hv : |H z| ≤ 2*|z|+18)
    (ht : |t| ≤ 0.6) (a g : ℝ) :
    -(0.00005*exp (7-|z|)) ≤ charge t a c g H z := by
  have hn : z ∉ Ioo (-5:ℝ) 0 := by
    intro hx
    have hq := abs_of_neg hx.2
    linarith only [hz,hx.1,hq]
  have hs : |z|-0.6 ≤ |z-t| := by
    have he := abs_add_le (z-t) t
    rw [sub_add_cancel] at he
    linarith only [he,ht]
  rw [charge,discount,indicator_of_notMem hn,zero_add]
  linarith only [far_basic hz hv ht,far_score hz hv hc.1,far_pdf hz hs,
    far_pdf hz (y:=z) (by linarith)]

theorem far_whole {c d : Tune} (hc : regular c) (hd : regular d)
    (hH : ∀ z, |H z| ≤ 2*|z|+18) (ht : |t| ≤ 0.6) (ha : t ∈ shortInterval a) (g : ℝ)
    (hz : 7 ≤ |z|) :
    -(0.00005*exp (7-|z|)) ≤ whole t a c d g H z :=
  blend_high (part_unit ha) (far_charge hc hz (hH z) ht a g)
    (far_charge hd hz (hH z) ht (a+0.025) g)

theorem far_integral (hi : Integrable H)
    (he : ∀ z, 7 ≤ |z| → -(0.00005*exp (7-|z|)) ≤ H z) :
    (∫ z in Ioc (-7:ℝ) 7, H z) - 0.0001 ≤ ∫ z, H z := by
  have hn : Disjoint (Iic (-7:ℝ)) (Ioi 7) := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact not_lt_of_ge (le_trans (mem_Iic.mp hx) (by norm_num : (-7:ℝ) ≤ 7)) (mem_Ioi.mp hx')
  let K := -(0.00005*exp 7)
  have h1 : (∫ z in Iic (-7:ℝ), K*exp z) ≤ ∫ z in Iic (-7:ℝ), H z := by
    apply setIntegral_mono_on ((integrableOn_exp_Iic _).const_mul K) hi.integrableOn measurableSet_Iic
    intro z hz
    have hz' := mem_Iic.mp hz
    have hh := he z (by linarith only [neg_le_abs z,hz'])
    rw [abs_of_neg (by linarith only [hz']),sub_neg_eq_add,Real.exp_add] at hh
    unfold K;linarith only [hh]
  have h2 : (∫ z in Ioi (7:ℝ), K*exp (-z)) ≤ ∫ z in Ioi (7:ℝ), H z := by
    apply setIntegral_mono_on ((integrableOn_exp_neg_Ioi _).const_mul K) hi.integrableOn measurableSet_Ioi
    intro z hz
    have hz' := mem_Ioi.mp hz
    have hh := he z (by linarith only [le_abs_self z,hz'])
    rw [abs_of_pos (by linarith only [hz']),sub_eq_add_neg,Real.exp_add] at hh
    unfold K;linarith only [hh]
  rw [integral_const_mul,integral_exp_Iic] at h1
  rw [integral_const_mul,integral_exp_neg_Ioi] at h2
  have h0 : K*exp (-7) = -0.00005 := by
    rw [show K= -(0.00005*exp 7) from rfl,neg_mul,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  rw [← integral_add_compl measurableSet_Ioc hi,compl_Ioc,setIntegral_union hn measurableSet_Ioi
    hi.integrableOn hi.integrableOn]
  rw [sub_eq_add_neg]
  apply add_le_add le_rfl
  have he' := add_le_add h1 h2
  rw [h0] at he'
  exact le_trans (by norm_num : (-0.0001:ℝ) ≤ -0.00005 + -0.00005) he'

end Wits.Gaussian.Local.Low.Incoming
