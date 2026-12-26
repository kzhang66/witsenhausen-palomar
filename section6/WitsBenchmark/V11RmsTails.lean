/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V11TailFourth
public import Wits.ResolutionMoment
public import WitsBenchmark.PracHeight
public import Wits.CentralCurvature

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace RMS
open Transfer Reference TableBound
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {r s t u v w d m : ℝ}
theorem tail_three (r : ℝ) : (∫ z in Ici r, z^3 ∂noise) = (r^2+2)*bell r := by
  have h2 (x : ℝ) : HasDerivAt (fun t => -((t^2+2)*bell t)) (x^3*bell x) x := by
    have he : bell = fun t => unitFactor * W t 0 := funext (normalize 0)
    rw [he]
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).fun_pow 2).add_const 2).fun_mul ((WD x 0).const_mul unitFactor)).fun_neg) (Eq.symm ?_)
    ring
  have hf : Integrable (fun z => -((z^2+2)*bell z)) := by
    simp_rw [add_mul]
    exact ((normal_int 2).add ((integrable_gaussianPDFReal 0 1).const_mul _)).neg
  have hi : Integrable (fun z => z^3*bell z) := normal_int 3
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := r)
    (fun x _ => h2 x) hi.integrableOn hf.integrableOn
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := r) (fun x _ => h2 x) hi.integrableOn ht
  rw [zero_sub,neg_neg] at he
  rw [← integral_indicator measurableSet_Ici,noise,integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← he,← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Ici r <;> simp [hz,bell,mul_comm]

theorem small_bell : bell 1 ≤ 1/4 ∧ bell 0 ≤ 2/5 := by
  have hu := Local.Low.GridBound.unit_upper
  have h : Real.exp (1/2) ≥ 1.6 := by
    have hg := Real.add_one_le_exp (1/4)
    have h' := Real.add_one_le_exp (1/8)
    rw [show (1:ℝ)/2 = 1/4+1/4 by norm_num,Real.exp_add]
    rw [show (1:ℝ)/4 = 1/8+1/8 by norm_num,Real.exp_add] at *
    nlinarith [sq_nonneg (Real.exp (1/8)^2-1.265625)]
  simp only [bell,normalize,W,sub_zero,one_pow,neg_div,Real.exp_neg]
  constructor
  · rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith
  norm_num
  linarith
end RMS

end Wits.Gaussian.V11
