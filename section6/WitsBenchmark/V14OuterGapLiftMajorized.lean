/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {r y u : ℝ} {T h : ℝ → ℝ}

theorem Initial.weighted (h₀ : Initial p T h r u) (y : ℝ) :
    ∀ᵐ x ∂p.source, region r y x ≤ (u+H y-T x)*likelihood (T x-u) y := by
  have hn : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
  filter_upwards [hn] with x hx
  simp only [region,indicator,mem_Ioc,mem_Ioi]
  rcases lt_or_gt_of_ne hx with hl|hl
  · rw [if_neg (by rintro ⟨_,_⟩;linarith),if_neg (by linarith),zero_add]
    exact mul_nonneg (by linarith only [ordered p.Kpos hl (h₀.policy.opt x) h₀.first,H_pos y])
      (Real.exp_pos _).le
  have hi := sub_nonneg.mpr (ordered p.Kpos hl h₀.first (h₀.policy.opt x))
  rcases le_or_gt x (r+3.25) with hr|hr
  · rw [if_pos ⟨hl,hr⟩,if_neg (not_lt.mpr hr),add_zero]
    have he := h₀.near x ⟨hl,hr⟩
    have hm := near_weight (j:=T x-u) ⟨hi,by linarith⟩ y
    have ha : H y*std y ≤ H y*likelihood (T x-u) y :=
      mul_le_mul_of_nonneg_left hm.1 (H_pos y)
    have hb : (T x-u)*likelihood (T x-u) y ≤ (0.074*(x-r))*early y :=
      mul_le_mul (by linarith) hm.2 (Real.exp_pos _).le (by linarith)
    linarith only [ha,hb]
  · rw [if_neg (by rintro ⟨_,_⟩;linarith),if_pos hr,zero_add]
    have he : (T x-u)*likelihood (T x-u) y ≤ later y := by
      apply le_trans _ (optimizer (le_max_right y 0) (T x-u))
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub
        (mul_le_mul_of_nonneg_left (le_max_left y 0) hi) le_rfl)) hi
    linarith only [he,mul_nonneg (H_pos y)
      (show 0 ≤ likelihood (T x-u) y from (Real.exp_pos _).le)]

theorem Initial.majorized (h₀ : Initial p T h r u) (y : ℝ) :
    h (u+y)-u ≤ H y := by
  have hh := h₀.policy
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hh.adm.sig.aemeasurable).mpr inferInstance
  have hi := actual p hh.adm.sig u (-H y) (-y)
  have hr := integrate_region h₀.scale h₀.cut y
  have hn : 0 ≤ ∫ x, cost T u (-H y) (-y) x ∂p.source := by
    have he := mul_nonneg hr.2 (Real.exp_pos (-y^2/2)).le
    rw [←integral_mul_const] at he
    refine he.trans (integral_mono_ae (hr.1.mul_const _) hi.1 ?_)
    filter_upwards [h₀.weighted y] with x hx
    rw [cost,factor (T x) u (-y)]
    simp only [sub_neg_eq_add,neg_sq,
      show likelihood (u-T x) (-y) = likelihood (T x-u) y by
        unfold likelihood;congr 1;ring]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
  rw [hi.2,sub_nonneg,sub_neg_eq_add,sub_neg_eq_add] at hn
  rw [hh.fit,sub_le_iff_le_add,add_comm (H y) u,post,div_le_iff₀ (Zpos _ _)]
  exact hn

end Lift
end Gap

end Wits.Gaussian.V14.Outer
