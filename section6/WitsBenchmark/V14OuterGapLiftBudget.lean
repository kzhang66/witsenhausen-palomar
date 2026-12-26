/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftTail
public import Wits.ResolutionMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

open TableBound Local.Low

theorem small_tail : 10*bell 5 < 0.0001 := by
  have hh := down 25000000
  rw [show ((25000000:ℤ):ℝ)/2000000 = 5^2/2 by norm_num] at hh
  have hq : 100000 < ex (e 25000000) := by
    have he : 100000000000000000000 < e 25000000 := by decide +kernel
    have hp := (Int.cast_lt (R:=ℝ)).mpr he
    push_cast at hp
    unfold ex
    linarith only [hp]
  unfold bell gaussianPDFReal
  simp only [NNReal.coe_one,sub_zero,mul_one,neg_div,Real.exp_neg]
  rw [←mul_assoc,←div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  linarith only [normal_high,hh,hq]

theorem tail_integral {f : ℝ → ℝ} (hi : Integrable f noise)
    (hf : ∀ x, 5 ≤ |x| → f x ≤ x^2-1) :
    (∫ x, f x ∂noise) ≤ (∫ x in Ioc (-5) 5, f x ∂noise)+0.0001 := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  have hn : Integrable (fun x => x^2-1) noise := unit_second.1.sub (integrable_const _)
  have hs : (Ioc (-5:ℝ) 5)ᶜ = Iic (-5) ∪ Ioi 5 := by
    ext x;simp only [mem_compl_iff,mem_Ioc,mem_union,mem_Iic,mem_Ioi];constructor
    · intro h;by_cases h₁ : -5 < x
      · exact Or.inr (lt_of_not_ge (fun h₂ => h ⟨h₁,h₂⟩))
      · exact Or.inl (le_of_not_gt h₁)
    · rintro (h|h) ⟨h₁,h₂⟩ <;> linarith
  have hd : Disjoint (Iic (-5:ℝ)) (Ioi 5) := by
    rw [disjoint_left]; intro x hx hy
    linarith only [show x ≤ -5 from hx,show 5 < x from hy]
  rw [←integral_add_compl measurableSet_Ioc hi]
  apply add_le_add le_rfl
  apply le_trans (b:=∫ x in (Ioc (-5:ℝ) 5)ᶜ, x^2-1 ∂noise)
  · refine integral_mono_ae hi.integrableOn hn.integrableOn ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.compl)] with x hx
    rw [hs] at hx
    rcases hx with he|he
    · exact hf x (by linarith only [show x ≤ -5 from he,neg_le_abs x])
    · exact hf x (by linarith only [show 5 < x from he,le_abs_self x])
  · have he := Resolution.centered_left (-5) 0
    simp only [Resolution.centered,zero_mul,sub_zero,zero_sub,neg_neg,bell_neg] at he
    rw [hs,setIntegral_union hd measurableSet_Ioi hn.integrableOn hn.integrableOn,
      integral_Iic_eq_integral_Iio,←integral_Ici_eq_integral_Ioi,he,Resolution.tail_two]
    linarith only [small_tail]

theorem middle_integral (cv : Bool) (t d : ℝ) (m : ℝ → ℝ) :
    (∫ z in Ioc (-5:ℝ) 5, test cv t d m z ∂noise) =
      ∫ z in (-5:ℝ)..5, charge cv t d z (m z) := by
  rw [intervalIntegral.integral_of_le (by norm_num),←integral_indicator measurableSet_Ioc,
    ←integral_indicator measurableSet_Ioc,noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply integral_congr_ae
  filter_upwards with z
  simp only [charge,test,smul_eq_mul,indicator]
  split <;> simp

end Lift
end Gap

end Wits.Gaussian.V14.Outer
