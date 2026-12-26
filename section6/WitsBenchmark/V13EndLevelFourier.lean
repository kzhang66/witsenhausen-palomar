/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndLevelPeriod
public import WitsBenchmark.V13EndLevelFrequency_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

variable {M : ℝ}

theorem scale_harmonic (F : ℂ → ℂ) (hm : 0 < M) (n : ℤ) (x : ℝ) :
    harmonic n x * scale F M x =
      (M:ℂ)⁻¹ * tilt F (omega M n) ((x/M:ℝ):ℂ) := by
  have hmc : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : harmonic n x = Complex.exp (-(omega M n:ℂ)*I*((x/M:ℝ):ℂ)) := by
    rw [harmonic,fourier_coe_apply,omega]
    congr 1
    push_cast
    field_simp
  rw [he,scale,tilt]
  ring

theorem coefficient (h : Band F A B D) (hm : 0 < M) (n : ℤ) :
    fourierCoeff (circleSum h hm) n = ∫ x : ℝ, tilt F (omega M n) x := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0,div_one,one_smul,zero_add]
  simp_rw [circle_coe,periodicSum,smul_eq_mul]
  change (∫ x : ℝ in (0:ℝ)..1, harmonic n x * (∑' j : ℤ, scale F M (x+j))) = _
  rw [integrate_grid (scale_int h hm)]
  simp_rw [scale_harmonic F hm n]
  rw [integral_const_mul,Measure.integral_comp_div
    (fun x : ℝ => tilt F (omega M n) x) M,abs_of_pos hm,Complex.real_smul,
    inv_mul_cancel_left₀ (by exact_mod_cast hm.ne' : (M:ℂ) ≠ 0)]

theorem zero_coefficient (h : Band F A B D) (hm : 0 < M) :
    fourierCoeff (circleSum h hm) 0 = ∫ x : ℝ, F x := by
  simp [coefficient,omega,tilt]

theorem fourier_bound (h : Band F A B D) (hm : 0 < 10*A) (n : ℤ) :
    ‖fourierCoeff (circleSum h hm) n‖ ≤ B * dropRate^n.natAbs := by
  rw [coefficient]
  exact frequency_bound h n

theorem add_modes (h : Band F A B D) (hm : 0 < 10*A) :
    HasSum (fourierCoeff (circleSum h hm)) (periodicSum F (10*A) 0) := by
  have hs := Summable.of_norm_bounded (paired_rate B).summable (fourier_bound h hm)
  have he := has_pointwise_sum_fourier_series_of_summable (f:=circleSum h hm) hs
    ((0:ℝ):UnitAddCircle)
  simpa only [circle_coe,fourier_coe_apply,Complex.ofReal_zero,mul_zero,zero_div,
    Complex.exp_zero,smul_eq_mul,mul_one] using he

theorem grid_error (h : Band F A B D) :
    ‖periodicSum F (10*A) 0 - ∫ x : ℝ, F x‖ ≤ 2*B/(Real.exp (20*Real.pi)-1) := by
  have hm : 0 < 10*A := by linarith [h.large]
  rw [←zero_coefficient h hm]
  have hs := (add_modes h hm).sub (hasSum_ite_eq (0:ℤ) (fourierCoeff (circleSum h hm) 0))
  have hb := (paired_rate B).sub (hasSum_ite_eq (0:ℤ) B)
  rw [add_sub_cancel_left] at hb
  refine hs.norm_le_of_bounded hb fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simpa [hn] using fourier_bound h hm n

end Wits.Gaussian.V13.Discrete
