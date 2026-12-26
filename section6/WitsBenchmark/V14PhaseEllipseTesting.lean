/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseInterior
public import WitsBenchmark.V14PhaseEllipseShifts
public import WitsBenchmark.V13EndPathWNoiseTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {u y : ℝ} {f g : ℝ → ℝ}

def outside (y : ℝ) := (Ici (0:ℝ)).indicator (fun t => Real.exp (-(11*t))) (y-57)
def both (y : ℝ) := outside y+outside (-y)

theorem tail_integral : Integrable outside ∧ (∫ y, outside y) = 1/11 := by
  have he : (∫ y, outside y) = 1/11 := by
    unfold outside
    rw [integral_sub_right_eq_self _ 57,integral_indicator measurableSet_Ici,
      ←Measure.restrict_congr_set Ioi_ae_eq_Ici]
    have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ)<(↑(0:ℕ)+1) by norm_num)
      (show (0:ℝ)<11 by norm_num)
    rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right] at hh
    norm_num [Nat.factorial] at hh
    simpa only [neg_mul] using hh
  refine ⟨?_,he⟩
  by_contra h
  linarith [integral_undef h]

theorem both_integral : Integrable both ∧ (∫ y, both y) = 2/11 := by
  obtain ⟨hi,he⟩ := tail_integral
  refine ⟨hi.add hi.comp_neg,?_⟩
  unfold both
  rw [integral_add hi hi.comp_neg,integral_neg_eq_self,he]
  norm_num

theorem outside_nn (y : ℝ) : 0 ≤ outside y :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem both_tail (hy : 57 ≤ |y|) :
    Real.exp (-(11*(|y|-57))) ≤ both y := by
  have he : outside |y| = Real.exp (-(11*(|y|-57))) :=
    indicator_of_mem (mem_Ici.mpr (sub_nonneg.mpr hy)) _
  rw [←he,both]
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (outside_nn _)
  · rw [abs_of_nonpos h];exact le_add_of_nonneg_left (outside_nn _)

theorem beta_interior (u y : ℝ) :
    (1/10^11)*scaleInterior u y ≤ (1/10^15)*polyMajor u y := by
  have hh : (1/10^11)*(1+|y-u|) ≤ (1/10^15)*(60000+(y-u)^2*20000) := by
    nlinarith only [sq_nonneg (|y-u|-1),sq_abs (y-u),sq_nonneg (y-u)]
  rw [poly_eq,scaleInterior]
  linarith only [mul_le_mul_of_nonneg_right hh (bell_positive (y-u)).le]

theorem test_integrable (hc : Continuous f) (hb : ∀ y, |f y| ≤ shifts u y) :
    Integrable f := by
  refine (shifts_integral u).1.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  exact hb y

theorem integral_transfer (hu : |u| ≤ 45) (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ y, |f y| ≤ shifts u y) (hG : ∀ y, |g y| ≤ shifts u y)
    (hb : ∀ y, |y| ≤ 57 → |f y-g y| ≤ (1/10^11)*scaleInterior u y) :
    |(∫ y, f y) - ∫ y, g y| < 1/10^10 := by
  obtain ⟨hm,hm'⟩ := major_integral u
  obtain ⟨ht,ht'⟩ := both_integral
  have hi := hm.const_mul (1/10^15:ℝ)
  have hj := ht.const_mul (2/10^11:ℝ)
  rw [←integral_sub (test_integrable hf hF) (test_integrable hg hG),←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.add hj) (ae_of_all _ fun y => ?_)).trans_lt ?_
  · rw [Real.norm_eq_abs]
    change _ ≤ (1/10^15)*polyMajor u y+(2/10^11)*both y
    rcases le_total |y| 57 with h|h
    · exact ((hb y h).trans (beta_interior u y)).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (add_nonneg (outside_nn _) (outside_nn _))))
    have hh := (shifts_tail hu h).trans (mul_le_mul_of_nonneg_left (both_tail h) (by norm_num))
    linarith only [poly_nonneg u y,hh,hF y,hG y,abs_sub (f y) (g y)]
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,hm',ht']
  norm_num

end Ellipse

end Wits.Gaussian.V14.Phase
