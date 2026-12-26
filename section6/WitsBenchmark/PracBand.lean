/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracAvg
public import WitsBenchmark.LocalGeometry

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

structure Band (μ : Measure ℝ) (w b : ℝ) : Prop where
  pos : 0 < w
  cap : w ≤ 0.52
  back : 0 ≤ b
  front : b ≤ 2*w
  span : ∀ᵐ u ∂μ, -b ≤ u ∧ u ≤ 2*w-b

omit [IsProbabilityMeasure μ] in
theorem Band.size (hs : Band μ w b) : ∀ᵐ u ∂μ, |u| ≤ 2*w := by
  filter_upwards [hs.span] with u hu
  exact abs_le.mpr ⟨by linarith [hu.1,hs.front],by linarith [hu.2,hs.back]⟩

theorem Band.mean (hs : Band μ w b) (y : ℝ) :
    -b ≤ post μ y ∧ post μ y ≤ 2*w-b := by
  have h0 := Zpos μ y
  rw [post,le_div_iff₀ h0,div_le_iff₀ h0,Z,M,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae ((Zint μ y).const_mul _) (Mint μ y)
    filter_upwards [hs.span] with u hu using mul_le_mul_of_nonneg_right hu.1 (Wpos y u).le
  apply integral_mono_ae (Mint μ y) ((Zint μ y).const_mul _)
  filter_upwards [hs.span] with u hu using mul_le_mul_of_nonneg_right hu.2 (Wpos y u).le

theorem Band.abs_mean (hs : Band μ w b) (y : ℝ) : |post μ y| ≤ 2*w :=
  abs_le.mpr ⟨by linarith [(hs.mean y).1,hs.front],by linarith [(hs.mean y).2,hs.back]⟩

def third (μ : Measure ℝ) (y : ℝ) := ∫ u, u^3*W y u ∂μ

theorem Band.third_int (hs : Band μ w b) (y : ℝ) : Integrable (fun u => u^3*W y u) μ := by
  apply (integrable_const ((2*w)^3)).mono' ((continuous_id.pow 3).mul (Wcont y)).aestronglyMeasurable
  filter_upwards [hs.size] with u hu
  erw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Wpos y u)]
  exact (mul_le_of_le_one_right (by positivity) (Wle y u)).trans
    (pow_le_pow_left₀ (abs_nonneg _) hu 3)

theorem Band.q_deriv (hs : Band μ w b) (y : ℝ) :
    HasDerivAt (Q μ) (third μ y-y*Q μ y) y := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t u => u^2*W t u) (F' := fun t u => u^2*((u-t)*W t u))
    (bound := fun _ => (2*w)^2) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))
    (.of_forall fun t => (Qint μ t).aestronglyMeasurable)
    (Qint μ y) (by apply Continuous.aestronglyMeasurable;unfold W;fun_prop)
    (by
      filter_upwards [hs.size] with u hu
      intro t _
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Wpos t u),abs_pow]
      exact (mul_le_of_le_one_right (sq_nonneg _) (weighted_abs t u)).trans
        (pow_le_pow_left₀ (abs_nonneg _) hu 2))
    (integrable_const _) (.of_forall fun u t _ => (WD t u).const_mul (u^2))
  have he : (∫ u, u^2*((u-y)*W y u) ∂μ) = third μ y-y*Q μ y := by
    simp_rw [show ∀ u, u^2*((u-y)*W y u) = u^3*W y u-y*(u^2*W y u) by intro u;ring]
    rw [integral_sub (hs.third_int _) ((Qint μ _).const_mul _),integral_const_mul]
    rfl
  rw [← he]
  exact h.2

end Wits.Gaussian.Local.Scatter
