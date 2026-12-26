/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWNoiseTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

theorem decay_positive (y : ℝ) : 0 ≤ twoSided60 y :=
  add_nonneg (outside_nonnegative _) (outside_nonnegative _)

theorem row_decay (hy : 60 ≤ |y|) (hu : |u| ≤ 45) (hh : |h y| ≤ 45) (force : Bool) :
    ‖integrandC force h u y‖ ≤ (500000*(0.4/10^48))*twoSided60 y := by
  have he : ‖(u:ℂ)-h y‖ ≤ 90 := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add hu hh).trans (by norm_num))
  have ht : ‖(y:ℂ)-u‖ ≤ |y|+45 := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add le_rfl hu)
  have ha : ‖integrandFactor force (u-h y) (y-u)‖ ≤ 500000*Real.exp (3*(|y|-60)) := by
    refine (factor_estimate force he ht).trans ?_
    linarith [Real.add_one_le_exp (3*(|y|-60))]
  rw [integrandC,norm_mul,←Complex.ofReal_sub y u,real_phi,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (bell_positive (y-u))]
  rw [←Complex.ofReal_sub y u] at ha
  refine (mul_le_mul_of_nonneg_right ha (bell_positive _).le).trans ?_
  rw [mul_assoc,mul_comm (Real.exp _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (decay15 hy hu) (by norm_num)

theorem truncation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {A : ℝ} (hp : 0 ≤ A) (hi : Integrable f)
    (hb : ∀ y, 60 ≤ |y| → ‖f y‖ ≤ A*twoSided60 y) :
    ‖(∫ y, f y)-(∫ y in (-60:ℝ)..60, f y)‖ ≤ A*(1/6) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-60:ℝ)≤60),
    ←integral_indicator measurableSet_Ioc,←integral_sub hi (hi.indicator measurableSet_Ioc),
    ←both_tails.2,←integral_const_mul]
  refine norm_integral_le_of_norm_le (both_tails.1.const_mul A) (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Ioc (-60:ℝ) 60
  · rw [indicator_of_mem hy,sub_self,norm_zero]
    exact mul_nonneg hp (decay_positive y)
  rw [indicator_of_notMem hy,sub_zero]
  apply hb
  by_contra! h
  exact hy ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩

theorem row_truncation (hm : Measurable h) (hh : ∀ y, |h y| ≤ 45)
    (hu : |u| ≤ 45) (force : Bool) :
    ‖(∫ y, integrandC force h u y)-(∫ y in (-60:ℝ)..60, integrandC force h u y)‖ <
      1/10^42 := by
  have hi : Integrable (integrandC force h u) := by
    refine (circleCap_int ‖(u:ℂ)‖).mono' ?_
      (ae_of_all _ fun y => (local_cap force (hh y) le_rfl).1)
    apply Measurable.aestronglyMeasurable
    unfold integrandC
    cases force <;> simp only [integrandFactor,complexPhi,Bool.false_eq_true,
      if_false,if_true] <;> fun_prop
  exact (truncation (by norm_num) hi (fun y hy => row_decay hy hu (hh y) force)).trans_lt
    (by norm_num)

end Wits.Gaussian.V13.FixedPath
