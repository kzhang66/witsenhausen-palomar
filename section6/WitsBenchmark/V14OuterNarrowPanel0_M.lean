/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterHalfAxis_M

@[expose] public section

/-! ### V14OuterNarrowPanel0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_0 : (-248558:ℝ)/10^6 < polyArea 5 0.5 0.000236 0 1.0942 := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_1 : (78194:ℝ)/10^6 < polyArea 10 0.52205 0 1.0942 1.4/(1+0.06) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_2 : (150417:ℝ)/10^6 < polyArea 10 0.52205 0 1.4 1.65/(1+0.35) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterNarrowPanel3 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_3 : (36110:ℝ)/10^6 < polyArea 10 0.52205 0 1.65 1.7/(1+0.5) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_4 : (33719:ℝ)/10^6 < polyArea 10 0.52205 0 1.7 1.75/(1+0.72) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_5 : (29822:ℝ)/10^6 < polyArea 10 0.52205 0 1.75 1.8/(1+1.06) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterNarrowPanel6 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_6 : (25171:ℝ)/10^6 < polyArea 10 0.52205 0 1.8 1.85/(1+1.56) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_7 : (20358:ℝ)/10^6 < polyArea 10 0.52205 0 1.85 1.9/(1+2.29) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_8 : (15759:ℝ)/10^6 < polyArea 10 0.52205 0 1.9 1.95/(1+3.38) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterNarrowPanel9 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_9 : (11798:ℝ)/10^6 < polyArea 10 0.52205 0 1.95 2/(1+4.98) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_10 : (12138:ℝ)/10^6 < polyArea 10 0.52205 0 2 2.1/(1+10.82) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

theorem panel_11 : (5804:ℝ)/10^6 < polyArea 10 0.52205 0 2.1 2.2/(1+23.53) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterNarrowPanel12 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem panel_12 : (2576:ℝ)/10^6 < polyArea 10 0.52205 0 2.2 2.3/(1+51.16) := by
  norm_num [polyArea,iTerm,Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterNarrowRadialBounds -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

theorem pre_root {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ 1.0942) : sameP x-0.000236 ≤ 0 := by
  have he : x^2 ≤ 1.19727364 := by nlinarith
  unfold sameP
  linarith only [he,mul_le_mul_of_nonneg_right he (sq_nonneg x)]

theorem after_root {x : ℝ} (hx : 1.0942 ≤ x) : 0 < sameP x := by
  have he : 1.19727364 ≤ x^2 := by nlinarith
  unfold sameP
  linarith only [he,sq_nonneg (x^2-1.19727364)]

theorem same_lower {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ 1.0942) :
    Discrete.polynomial 5 (0.5*x^2)*(sameP x-0.000236) ≤ sameTest x := by
  have he := Discrete.even_upper 5 (by decide) (by positivity : 0 ≤ (0.5:ℝ)*x^2)
  rw [show -(0.5*x^2) = -x^2/2 by ring] at he
  refine (mul_le_mul_of_nonpos_right he (pre_root hx hr)).trans ?_
  rw [sameTest,testM,threshold,if_pos (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact le_add_of_le_of_nonneg (le_min (by linarith) (pre_root hx hr)) (by positivity)

theorem positive_lower {x m : ℝ} (hx : 1.0942 ≤ x) (hm : 0 ≤ m) :
    Discrete.polynomial 10 (0.52205*x^2)*(sameP x-0)/(1+m) ≤ testM m x := by
  have ht := after_root hx
  have he := Discrete.odd_lower 10 (by decide) (by positivity : 0 ≤ (0.52205:ℝ)*x^2)
  rw [sub_zero,testM,min_eq_right ht.le,max_eq_left ht.le,zero_add,
    ←mul_div_assoc]
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right he ht.le).trans_eq ?_)
    (by positivity)
  rw [show -(0.52205*x^2) = -x^2/2 + -0.42^2*x^2/8 by ring,Real.exp_add]
  ring

theorem test_interval {l r m : ℝ} (hle : l ≤ r) (hm : ∀ x ∈ Ioo l r, threshold x = m) :
    IntervalIntegrable sameTest volume l r :=
  connected_integral (g:=testM m) hle (by unfold testM sameP;fun_prop)
    (fun x hx => by rw [sameTest,hm x hx])

theorem start_lower : polyArea 5 0.5 0.000236 0 1.0942 ≤
    ∫ x in (0:ℝ)..1.0942, sameTest x := by
  rw [←poly_eval]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (poly_integrable _ _ _ _ _)
    (test_interval (m:=0.06) (by norm_num) fun x hx => by
      rw [threshold,if_pos (by linarith [hx.2])])
    (fun _ hx => same_lower hx.1.le hx.2.le)

theorem panel_lower {l r m : ℝ} (hl : 1.0942 ≤ l) (hle : l ≤ r) (hp : 0 ≤ m)
    (hm : ∀ x ∈ Ioo l r, threshold x = m) :
    polyArea 10 0.52205 0 l r/(1+m) ≤ ∫ x in l..r, sameTest x := by
  rw [←poly_eval,←intervalIntegral.integral_div]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hle ((poly_integrable _ _ _ _ _).div_const _)
    (test_interval hle hm) (fun x hx => by
      rw [sameTest,hm x hx]
      exact positive_lower (hl.trans hx.1.le) hp)


end Wits.Gaussian.V14.Outer.Narrow
end
end
