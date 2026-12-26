/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathClose
public import WitsBenchmark.V13EndPathSwap
public import WitsBenchmark.V13EndPathEffort

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def smallCell (μ : Measure Ω) (U V : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ j : ℝ, ∀ᵐ x ∂μ, |current U V a x-j| ≤ 0.33

theorem midpoint_variance (h : Data μ U V M) (hc : smallCell μ U V a) (y : ℝ) :
    0 ≤ variance μ U V a y ∧ variance μ U V a y ≤ 0.66^2/4 := by
  obtain ⟨j,hj⟩ := hc
  rw [var_eq h]
  refine ⟨expect_nonneg h _ _ (fun _ => sq_nonneg _),?_⟩
  have hm := mass_pos h a y
  have hu : avg μ U V (cost y j a) ≤ 0.33^2*mass μ U V a y := by
    unfold mass avg
    rw [←integral_const_mul]
    refine integral_mono_ae (average_integrable h (by unfold cost bell gauss atTime; fun_prop))
      ((average_integrable h (by unfold bell gauss atTime;fun_prop)).const_mul _) ?_
    filter_upwards [hj] with x hx
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hx.trans (le_abs_self _))) (bell_pos _ _ _).le
  have hz : avg μ U V (factor y (post μ U V a y) a) = 0 := by
    rw [shift_first h,post,div_mul_cancel₀ _ hm.ne',sub_self]
  rw [shift_cost h y a (post μ U V a y) j,hz,mul_zero,sub_zero] at hu
  simp only [expect,raw,sub_sub_cancel]
  apply (div_le_iff₀ hm).mpr
  change avg μ U V (cost y (post μ U V a y) a) ≤ _
  linarith only [hu,mul_nonneg (sq_nonneg (j-post μ U V a y)) hm.le]

theorem zero_tangent {f g k : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (h' : ∀ t, HasDerivAt g (k t) t) (hz : g 0 = 0) (hle : ∀ t, 0 ≤ k t) (x : ℝ) :
    f 0 ≤ f x := by
  have ee : deriv f = g := funext fun t => (h t).deriv
  have he := Wits.Variation.phase (j:=f) (d:=0) (s:=x) (e:=0) (c:=0)
    (by
      intro t _
      rw [ee]
      exact ⟨(h _).differentiableAt,(h' _).differentiableAt,by rw [(h' _).deriv];exact hle _⟩)
    (by rw [ee,hz,abs_zero])
  simpa using he

end Wits.Gaussian.V13.FixedPath
