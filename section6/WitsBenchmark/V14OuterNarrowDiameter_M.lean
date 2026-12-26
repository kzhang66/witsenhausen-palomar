/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterLocalTilt

@[expose] public section

/-! ### V14OuterNarrowDiameter -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def smallCell (μ : Measure Ω) (U V : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ j : ℝ, ∀ᵐ x ∂μ, |current U V a x-j| ≤ 0.21

theorem midpoint_variance (h : Data μ U V M) (hc : smallCell μ U V a) (y : ℝ) :
    0 ≤ V13.FixedPath.variance μ U V a y ∧ V13.FixedPath.variance μ U V a y ≤ 0.42^2/4 := by
  obtain ⟨j,hj⟩ := hc
  rw [var_eq h]
  refine ⟨expect_nonneg h _ _ (fun _ => sq_nonneg _),?_⟩
  have hm := mass_pos h a y
  have hu : avg μ U V (cost y j a) ≤ 0.21^2*mass μ U V a y := by
    unfold mass avg
    rw [←integral_const_mul]
    refine integral_mono_ae (average_integrable h (by unfold cost bell gauss atTime; fun_prop))
      ((average_integrable h (by unfold bell gauss atTime;fun_prop)).const_mul _) ?_
    filter_upwards [hj] with x hx
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hx.trans (le_abs_self _))) (bell_pos _ _ _).le
  have hz : avg μ U V (factor y (V13.FixedPath.post μ U V a y) a) = 0 := by
    rw [shift_first h,V13.FixedPath.post,div_mul_cancel₀ _ hm.ne',sub_self]
  rw [shift_cost h y a (V13.FixedPath.post μ U V a y) j,hz,mul_zero,sub_zero] at hu
  simp only [expect,raw,sub_sub_cancel]
  apply (div_le_iff₀ hm).mpr
  change avg μ U V (cost y (V13.FixedPath.post μ U V a y) a) ≤ _
  linarith only [hu,mul_nonneg (sq_nonneg (j-V13.FixedPath.post μ U V a y)) hm.le]


end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterWideDiameter -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def smallCell (μ : Measure Ω) (U V : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ j : ℝ, ∀ᵐ x ∂μ, |current U V a x-j| ≤ 0.26

theorem midpoint_variance (h : Data μ U V M) (hc : smallCell μ U V a) (y : ℝ) :
    0 ≤ V13.FixedPath.variance μ U V a y ∧ V13.FixedPath.variance μ U V a y ≤ 0.52^2/4 := by
  obtain ⟨j,hj⟩ := hc
  rw [var_eq h]
  refine ⟨expect_nonneg h _ _ (fun _ => sq_nonneg _),?_⟩
  have hm := mass_pos h a y
  have hu : avg μ U V (cost y j a) ≤ 0.26^2*mass μ U V a y := by
    unfold mass avg
    rw [←integral_const_mul]
    refine integral_mono_ae (average_integrable h (by unfold cost bell gauss atTime; fun_prop))
      ((average_integrable h (by unfold bell gauss atTime;fun_prop)).const_mul _) ?_
    filter_upwards [hj] with x hx
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hx.trans (le_abs_self _))) (bell_pos _ _ _).le
  have hz : avg μ U V (factor y (V13.FixedPath.post μ U V a y) a) = 0 := by
    rw [shift_first h,V13.FixedPath.post,div_mul_cancel₀ _ hm.ne',sub_self]
  rw [shift_cost h y a (V13.FixedPath.post μ U V a y) j,hz,mul_zero,sub_zero] at hu
  simp only [expect,raw,sub_sub_cancel]
  apply (div_le_iff₀ hm).mpr
  change avg μ U V (cost y (V13.FixedPath.post μ U V a y) a) ≤ _
  linarith only [hu,mul_nonneg (sq_nonneg (j-V13.FixedPath.post μ U V a y)) hm.le]


end Wits.Gaussian.V14.Outer.Wide
end
end
