/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseStripCost_M
public import WitsBenchmark.V13EndPathWEnvelope
public import WitsBenchmark.V13EndPathZConstants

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

def shifts (u x : ℝ) :=
  4*10^12*(polyMajor (u+0.002) x + polyMajor (u-0.002) x)

def decayMax (u : ℝ) :=
  4*10^12*(600000*Real.exp ((u+0.002)^2)+600000*Real.exp ((u-0.002)^2))

variable {u x : ℝ}

theorem poly_eq (u x : ℝ) :
    polyMajor u x = (60000+(x-u)^2*20000)*gauss (x-u) := by
  unfold polyMajor
  ring

theorem poly_nonneg (u x : ℝ) : 0 ≤ polyMajor u x := by
  rw [poly_eq]
  exact mul_nonneg (by positivity) (bell_positive _).le

theorem shifts_bound (hu : |u| ≤ 47) (x : ℝ) :
    252*(1+|x-u|)*(gauss (x-u)*1.005)*columnMax x ≤ shifts u x := by
  rcases le_total 0 (x-u) with hd|hd
  · have h := strip_product_cost (x:=x) hu (r:=0.002)
      (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.002)]) (by rw [abs_of_nonneg hd])
    rw [←poly_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (poly_nonneg _ _)) (by norm_num))
  have h := strip_product_cost (x:=x) hu (r:=-0.002)
    (by rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<0.002)]) (by rw [abs_of_nonpos hd];ring)
  rw [←poly_eq,←sub_eq_add_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (poly_nonneg _ _)) (by norm_num))

theorem shifts_integral (u : ℝ) : Integrable (shifts u) ∧ (∫ x, shifts u x) ≤ 10^18 := by
  obtain ⟨hp,h₁⟩ := major_integral (u+0.002)
  obtain ⟨hm,h₂⟩ := major_integral (u-0.002)
  refine ⟨(hp.add hm).const_mul _,?_⟩
  unfold shifts
  rw [integral_const_mul,integral_add hp hm,h₁,h₂]
  norm_num

theorem shifts_tail (hu : |u| ≤ 45) (hx : 57 ≤ |x|) :
    shifts u x ≤ (1/10^11)*Real.exp (-(11*(|x|-57))) := by
  have h₁ (t : ℝ) (ht : |t| ≤ 45.01) :
      polyMajor t x ≤ (8/10^25)*Real.exp (-(11*(|x|-57))) := by
    rw [poly_eq]
    exact tail_decay hx (by linarith only [ht,abs_sub_abs_le_abs_sub x t])
      (by linarith only [density_limit])
  have hp := h₁ (u+0.002) ((abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.002)]; linarith only [hu]))
  have hm := h₁ (u-0.002) ((abs_sub _ _).trans (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.002)]; linarith only [hu]))
  unfold shifts
  linarith only [hp,hm,Real.exp_pos (-(11*(|x|-57)))]

end Ellipse

end Wits.Gaussian.V14.Phase
