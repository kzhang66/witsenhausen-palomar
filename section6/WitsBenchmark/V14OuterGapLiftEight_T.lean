/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterGapLiftLive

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
variable {p : Parameters} {T h : ℝ → ℝ} {r u d z : ℝ}

theorem H_eight : H (-8) < 0.5 := by
  have he : Real.exp 2 < 8 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9,Real.exp_pos 1]
  have hq : Real.exp (0.241*8+0.241^2/2) ≤ 8 :=
    (Real.exp_le_exp.mpr (by norm_num : (0.241:ℝ)*8+0.241^2/2 ≤ 2)).trans he.le
  have hr : root 0 = 1 := by
    have hh : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num [root,hh]
  have ha : gain (root 0) 0 ≤ 1 := by
    rw [hr,gain,one_mul,likelihood,Real.exp_le_one_iff]
    norm_num
  unfold H
  simp only [max_eq_right (by norm_num : (-8:ℝ) ≤ 0),neg_neg,max_eq_left (by norm_num : (0:ℝ) ≤ 8),
    mul_zero,Real.exp_zero,mul_one]
  apply lt_of_le_of_lt (mul_le_mul (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by norm_num))) (by norm_num))
      hq (Real.exp_pos _).le (by norm_num))
  norm_num


theorem eight_bell : 16*bell 8 < 1e-13 := by
  have hh := down 64000000
  rw [show ((64000000:ℤ):ℝ)/2000000 = 8^2/2 by norm_num] at hh
  have hq : 70000000000000 < ex (e 64000000) := by
    have he : 70000000000000000000000000000 < e 64000000 := by decide +kernel
    have hp := (Int.cast_lt (R:=ℝ)).mpr he
    push_cast at hp
    unfold ex
    linarith only [hp]
  unfold bell gaussianPDFReal
  simp only [NNReal.coe_one,sub_zero,mul_one,neg_div,Real.exp_neg]
  rw [←mul_assoc,←div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  linarith only [normal_high,hh,hq]

theorem eight_moment :
    (∫ z in (Ioc (-8:ℝ) 8)ᶜ, z^2-1 ∂noise) < 1e-13 := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  have hn : Integrable (fun x => x^2-1) noise := unit_second.1.sub (integrable_const _)
  have hs : (Ioc (-8:ℝ) 8)ᶜ = Iic (-8) ∪ Ioi 8 := by
    ext x;simp only [mem_compl_iff,mem_Ioc,mem_union,mem_Iic,mem_Ioi];constructor
    · intro h;by_cases h₁ : -8 < x
      · exact Or.inr (lt_of_not_ge (fun h₂ => h ⟨h₁,h₂⟩))
      · exact Or.inl (le_of_not_gt h₁)
    · rintro (h|h) ⟨h₁,h₂⟩ <;> linarith
  have hd : Disjoint (Iic (-8:ℝ)) (Ioi 8) := by
    rw [disjoint_left]; intro x hx hy
    linarith only [show x ≤ -8 from hx,show 8 < x from hy]
  have he := Resolution.centered_left (-8) 0
  simp only [Resolution.centered,zero_mul,sub_zero,zero_sub,neg_neg,bell_neg] at he
  rw [hs,setIntegral_union hd measurableSet_Ioi hn.integrableOn hn.integrableOn,
    integral_Iic_eq_integral_Iio,←integral_Ici_eq_integral_Ioi,he,Resolution.tail_two]
  linarith only [eight_bell]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
