/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathSeparation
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

def offsetMoment (μ : Measure Ω) (U V : Ω → ℝ) (a y c : ℝ) :=
  avg μ U V (factor y c a)

theorem bound_inside (h : Data μ U V M) {c z : ℝ} (hy : |y-c| ≤ z)
    (hu : ∀ᵐ x ∂μ, |current U V a x-c| ≤ 0.66) :
    μ.real univ*gauss (z+0.66) ≤ mass μ U V a y ∧
    |offsetMoment μ U V a y c| ≤ 0.66*mass μ U V a y := by
  have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
  have hj := average_integrable h (F:=factor y c a)
    (by unfold factor bell gauss atTime;fun_prop)
  unfold offsetMoment mass avg
  constructor
  · rw [←smul_eq_mul,←integral_const]
    exact integral_mono_ae (integrable_const _) hi (hu.mono fun x hx => likelihood_lower hy hx)
  · rw [←integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hj.abs (hi.const_mul _) ?_)
    filter_upwards [hu] with x hx
    unfold factor
    rw [abs_mul,abs_of_pos (bell_pos _ _ _)]
    exact mul_le_mul_of_nonneg_right hx (bell_pos _ _ _).le

def remoteCap (μ : Measure Ω) (z D₀ : ℝ) :=
  μ.real univ * ((D₀+0.66)*gauss (D₀-z))

theorem bound_outside (h : Data μ U V M) {c z D₀ : ℝ} (hy : |y-c| ≤ z)
    (hz : z ≤ 2.15) (hD : 5.5 ≤ D₀) (hu : ∀ᵐ x ∂μ, D₀ ≤ |current U V a x-c|) :
    6.16 * mass μ U V a y ≤ remoteCap μ z D₀ ∧
    |offsetMoment μ U V a y c| ≤ remoteCap μ z D₀ := by
  have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
  have hj := average_integrable h (F:=factor y c a)
    (by unfold factor bell gauss atTime;fun_prop)
  unfold offsetMoment mass avg remoteCap
  rw [←smul_eq_mul (μ.real univ),←integral_const,←integral_const_mul]
  constructor
  · refine integral_mono_ae (hi.const_mul _) (integrable_const _) ?_
    filter_upwards [hu] with x hx
    exact mul_le_mul (by linarith) (likelihood_upper hy hz hD hx).1
      (bell_pos _ _ _).le (by linarith)
  · refine abs_integral_le_integral_abs.trans (integral_mono_ae hj.abs (integrable_const _) ?_)
    filter_upwards [hu] with x hx
    unfold factor
    rw [abs_mul,abs_of_pos (bell_pos _ _ _)]
    exact (likelihood_upper hy hz hD hx).2

end Wits.Gaussian.V13.FixedPath
