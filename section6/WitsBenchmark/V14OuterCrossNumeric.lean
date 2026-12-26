/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterHalfAxis_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13

theorem endpoint_exp : exponential 0.8 ≤ 0.16 ∧ exponential 1.17 ≤ 0.50 := by
  have h₁ := Discrete.even_upper 9 (by decide) (by norm_num : (0:ℝ) ≤ 1.86)
  have h₂ := Discrete.even_upper 7 (by decide) (by norm_num : (0:ℝ) ≤ 0.713)
  unfold exponential
  rw [show (3.10:ℝ)*(0.8-1.4) = -1.86 by norm_num,
    show (3.10:ℝ)*(1.17-1.4) = -0.713 by norm_num]
  constructor
  · exact h₁.trans (by norm_num [Discrete.polynomial,Finset.sum_range_succ,Nat.factorial])
  · exact h₂.trans (by norm_num [Discrete.polynomial,Finset.sum_range_succ,Nat.factorial])

theorem distinct_integral :
    (0.01:ℝ) < -1.02*Real.exp (-3.10*1.4)/4 +
      (∫ x in (0:ℝ)..1.4, min (testB x) 0 * Real.exp (3.10*(x-1.4))) +
      ∫ x in (1.4:ℝ)..1.65, testB x := by
  obtain ⟨h₁,h₂,h₃,_⟩ := neg_integrable
  change (0.01:ℝ) < -1.02*Real.exp (-3.10*1.4)/4 +
    (∫ x in (0:ℝ)..1.4, negativeB x) + ∫ x in (1.4:ℝ)..1.65, testB x
  rw [show Real.exp (-3.10*1.4) = exponential 0 by unfold exponential;congr 1;ring,
    ←intervalIntegral.integral_add_adjacent_intervals (h₁.trans h₂) h₃,
    ←intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have ha := first_piece
  have hb := second_piece
  have hd (x : ℝ) : x/3.10 = x*10/31 := by ring
  have he (x : ℝ) : x/4 = x*10/40 := by ring
  simp only [hd,he] at ha hb ⊢
  linarith only [ha,hb,third_piece,last_piece,endpoint_exp.1,endpoint_exp.2,
    show 0 < exponential 0 from Real.exp_pos _]

end Wits.Gaussian.V14.Outer
