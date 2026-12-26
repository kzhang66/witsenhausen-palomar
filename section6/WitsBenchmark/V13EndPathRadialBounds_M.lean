/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathHalfAxis_M

@[expose] public section

/-! ### V13EndPathRadialBounds -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

theorem pre_root {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ 1.2) : sameP x-0.0052 ≤ 0 := by
  have he : x^2 ≤ 1.44 := by nlinarith
  unfold sameP
  linarith only [he,mul_le_mul_of_nonneg_right he (sq_nonneg x)]

theorem after_root {x : ℝ} (hx : 1.2 ≤ x) : 0 < sameP x := by
  have he : 1.44 ≤ x^2 := by nlinarith
  unfold sameP
  linarith only [he,sq_nonneg (x^2-1.44)]

theorem same_lower {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ 1.2) :
    Discrete.polynomial 5 (0.5*x^2)*(sameP x-0.0052) ≤ sameTest x := by
  have he := Discrete.even_upper 5 (by decide) (by positivity : 0 ≤ (0.5:ℝ)*x^2)
  rw [show -(0.5*x^2) = -x^2/2 by ring] at he
  refine (mul_le_mul_of_nonpos_right he (pre_root hx hr)).trans ?_
  rw [sameTest,testM,threshold,if_pos (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact le_add_of_le_of_nonneg (le_min (by linarith) (pre_root hx hr)) (by positivity)

theorem positive_lower {x m : ℝ} (hx : 1.2 ≤ x) (hm : 0 ≤ m) :
    Discrete.polynomial 10 (0.55445*x^2)*(sameP x-0)/(1+m/6.16) ≤ testM m x := by
  have ht := after_root hx
  have he := Discrete.odd_lower 10 (by decide) (by positivity : 0 ≤ (0.55445:ℝ)*x^2)
  rw [sub_zero,testM,min_eq_right ht.le,max_eq_left ht.le,zero_add,
    show (5.5:ℝ)+0.66 = 6.16 by norm_num,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right he ht.le).trans_eq ?_)
    (by positivity)
  rw [show -(0.55445*x^2) = -x^2/2 + -0.66^2*x^2/8 by ring,Real.exp_add]
  ring

theorem test_interval {l r m : ℝ} (hle : l ≤ r) (hm : ∀ x ∈ Ioo l r, threshold x = m) :
    IntervalIntegrable sameTest volume l r :=
  connected_integral (g:=testM m) hle (by unfold testM sameP;fun_prop)
    (fun x hx => by rw [sameTest,hm x hx])

theorem start_lower : polyArea 5 0.5 0.0052 0 1.2 ≤
    ∫ x in (0:ℝ)..1.2, sameTest x := by
  rw [←poly_eval]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (poly_integrable _ _ _ _ _)
    (test_interval (m:=0.044) (by norm_num) fun x hx => by
      rw [threshold,if_pos (by linarith [hx.2])])
    (fun _ hx => same_lower hx.1.le hx.2.le)

theorem panel_lower {l r m : ℝ} (hl : 1.2 ≤ l) (hle : l ≤ r) (hp : 0 ≤ m)
    (hm : ∀ x ∈ Ioo l r, threshold x = m) :
    polyArea 10 0.55445 0 l r/(1+m/6.16) ≤ ∫ x in l..r, sameTest x := by
  rw [←poly_eval,←intervalIntegral.integral_div]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hle ((poly_integrable _ _ _ _ _).div_const _)
    (test_interval hle hm) (fun x hx => by
      rw [sameTest,hm x hx]
      exact positive_lower (hl.trans hx.1.le) hp)

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathRadialExact -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
theorem panel_0 : (-0.472:ℝ) < polyArea 5 0.5 0.0052 0 1.2 := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_1 : (0.037:ℝ) < polyArea 10 0.55445 0 1.2 1.4/(1+0.044/6.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_2 : (0.111:ℝ) < polyArea 10 0.55445 0 1.4 1.6/(1+0.183/6.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_3 : (0.156:ℝ) < polyArea 10 0.55445 0 1.6 1.8/(1+0.976/6.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_4 : (0.106:ℝ) < polyArea 10 0.55445 0 1.8 1.95/(1+3.416/6.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_5 : (0.051:ℝ) < polyArea 10 0.55445 0 1.95 2.05/(1+7.808/6.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_6 : (0.029:ℝ) < polyArea 10 0.55445 0 2.05 2.15/(1+17.812/6.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V13.FixedPath
end
end
