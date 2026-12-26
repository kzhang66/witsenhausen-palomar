/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowMoment_M
public import WitsBenchmark.V13EndPathSwap
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow
open V13.FixedPath
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} {a y M : ℝ}
variable [IsFiniteMeasure μ]
def offsetMoment (μ : Measure Ω) (U V : Ω → ℝ) (a y c : ℝ) :=
  avg μ U V (factor y c a)

variable {W : ℝ}

theorem bound_inside (h : Data μ U V M) {c z : ℝ} (hy : |y-c| ≤ z)
    (hu : ∀ᵐ x ∂μ, |current U V a x-c| ≤ W) :
    μ.real univ*gauss (z+W) ≤ mass μ U V a y ∧
    |offsetMoment μ U V a y c| ≤ W*mass μ U V a y := by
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


theorem bound_outside (h : Data μ U V M) {c z D₀ : ℝ} (hy : |y-c| ≤ z)
    (hW : 0 ≤ W) (hz : z ≤ 2.3) (hD : 5.39 ≤ D₀) (hu : ∀ᵐ x ∂μ, D₀ ≤ |current U V a x-c|) :
    mass μ U V a y ≤ μ.real univ * gauss (D₀-z) ∧
    |offsetMoment μ U V a y c| ≤ (D₀+W)*(μ.real univ * gauss (D₀-z)) := by
  have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
  have hj := average_integrable h (F:=factor y c a)
    (by unfold factor bell gauss atTime;fun_prop)
  unfold offsetMoment mass avg
  rw [←smul_eq_mul (μ.real univ),←integral_const,←integral_const_mul]
  constructor
  · refine integral_mono_ae hi (integrable_const _) ?_
    filter_upwards [hu] with x hx
    exact (likelihood_upper hy hW hz hD hx).1
  · refine abs_integral_le_integral_abs.trans (integral_mono_ae hj.abs (integrable_const _) ?_)
    filter_upwards [hu] with x hx
    unfold factor
    rw [abs_mul,abs_of_pos (bell_pos _ _ _)]
    exact (likelihood_upper hy hW hz hD hx).2

end Wits.Gaussian.V14.Outer
