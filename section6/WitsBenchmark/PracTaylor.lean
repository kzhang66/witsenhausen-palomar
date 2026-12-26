/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRows
public import WitsBenchmark.CP85TallyTrialBins_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

def F (x : ℝ) := ∫ t in (0:ℝ)..1, exp (t*x)
def G (x : ℝ) := ∫ t in (0:ℝ)..1, (1-t)*exp (t*x)

theorem F_eq (x : ℝ) : x*F x = exp x-1 := by
  have h (t : ℝ) : HasDerivAt (fun u => exp (u*x)) (x*exp (t*x)) t := by
    convert ((hasDerivAt_id' t).mul_const x).exp using 1;ring_nf
  rw [F,← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h t) ((show Continuous (fun t => x*exp (t*x)) by fun_prop).intervalIntegrable _ _)]
  rw [one_mul,zero_mul,Real.exp_zero]

theorem G_eq (x : ℝ) : x^2*G x = exp x-1-x := by
  have h (t : ℝ) : HasDerivAt (fun u => (1+x*(1-u))*exp (u*x)) (x^2*((1-t)*exp (t*x))) t := by
    convert ((((hasDerivAt_id' t).const_sub (1:ℝ)).const_mul x).const_add 1).mul
      ((hasDerivAt_id' t).mul_const x).exp using 1
    ring_nf
  rw [G,← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h t)
    ((show Continuous (fun t => x^2*((1-t)*exp (t*x))) by fun_prop).intervalIntegrable _ _)]
  rw [zero_mul,Real.exp_zero]; ring_nf

theorem F_mono : Monotone F := by
  intro x y h
  apply intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  exact fun t ht => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.1)

theorem G_mono : Monotone G := by
  intro x y h
  apply intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  exact fun t ht => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.1)) (sub_nonneg.mpr ht.2)

theorem F_nn (x : ℝ) : 0 ≤ F x :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => (Real.exp_pos _).le)

theorem G_nn (x : ℝ) : 0 ≤ G x :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ h => mul_nonneg
    (sub_nonneg.mpr h.2) (Real.exp_pos _).le)

theorem F_base : F 0=1 := by simp [F]

theorem G_base : G 0=1/2 := by
  simp only [G,mul_zero,Real.exp_zero,mul_one]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
  norm_num

end Wits.Gaussian.Local.Low.GridBound
