/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathGrowth
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem power_growth (n : ℕ) (y : ℝ) :
    (1+|y|)^n ≤ (2:ℝ)^n*(1+|y|^n) := by
  rcases le_total |y| 1 with h|h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+|y| ≤ 2) n).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1+|y| ≤ 2*|y|) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem gaussian_growth (n : ℕ) :
    Integrable (fun y : ℝ => (1+|y|^n)*Real.exp (-(y^2)/4)) := by
  have h₀ := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  have h₁ : Integrable (fun y : ℝ => y^n*Real.exp (-(1/4)*y^2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq
      (by norm_num : (0:ℝ)<1/4) (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (-1:ℝ)<(n:ℝ))
  refine (h₀.add h₁.abs).congr (.of_forall fun y => ?_)
  simp only [Pi.add_apply,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _),
    show -(y^2)/4 = -(1/4)*y^2 by ring]
  ring

theorem dominated (h : Data μ U V M) (a : ℝ) {g : ℝ → ℝ} (hg : Growth g) :
    Integrable (fun y => mass μ U V a y*g y) := by
  obtain ⟨R,_,_,hu⟩ := radius h a
  obtain ⟨hc,B,n,hb,hw⟩ := hg
  have hd := (observation_cont h a).1
  have hi := (gaussian_growth n).const_mul
    ((μ.real univ * unitFactor * Real.exp (R^2/2))*B*2^n)
  refine hi.mono' (hd.mul hc).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mass_pos h _ _)]
  have hp := upper_mass h (hu a (Metric.mem_ball_self zero_lt_one)) y
  refine (mul_le_mul hp ((hw y).trans (mul_le_mul_of_nonneg_left (power_growth n y) hb))
    (abs_nonneg _) ((mass_pos h _ _).le.trans hp)).trans_eq ?_
  unfold tail;ring

end Wits.Gaussian.V13.FixedPath
