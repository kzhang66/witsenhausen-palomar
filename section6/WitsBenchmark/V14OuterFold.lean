/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterColumns
public import WitsBenchmark.V14OuterCost

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.FixedPath
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {ν : ι → Measure ℝ} [∀ i, IsFiniteMeasure (ν i)]
    {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {W : ι → ℝ} {M a : ℝ} {U T V : ℝ → ℝ}

omit [IsFiniteMeasure μ] [DecidableEq ι] in
theorem Bands.global_data (h : Bands μ ν U V M a J D₀ W) : Data μ U V M := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := h.data i
  refine ⟨?_,hi.size,hi.first,hi.second,?_⟩
  · intro he
    have hf : ∀ᵐ _ ∂μ, False := by rw [he];simp
    rw [h.split,←Measure.sum_fintype,Measure.ae_sum_iff] at hf
    have hn : NeZero (ν i) := ⟨hi.nonzero⟩
    exact (hf i).exists.choose_spec
  · rw [h.split,←Measure.sum_fintype,Measure.ae_sum_iff]
    exact fun j => (h.data j).bounds

theorem fold_curvature (hx : ∀ᵐ x ∂μ, |x| ≤ 50)
    (h : Bands μ ν U (T-U) M a J D₀ W)
    (ht : ∀ i, Table (weights ν) D₀ W i) :
    (1/2)*deriv (deriv (fun t => fittedJ μ 0.04 (along U T t))) a ≥
      0.04*(∫ x, (T x-U x)^2 ∂μ) := by
  rw [(differentiated h.global_data (by norm_num) hx 0.04 a).2.deriv]
  linarith only [fitted_convexity h.global_data h ht]

theorem fold_restricted {L : ℝ} (hl : L ≤ 50)
    (h : Bands (μ.restrict (Icc (-L) L)) ν U (T-U) M a J D₀ W)
    (ht : ∀ i, Table (weights ν) D₀ W i) :
    (1/2)*deriv (deriv (fun t => fittedJ (μ.restrict (Icc (-L) L)) 0.04 (along U T t))) a ≥
      0.04*(∫ x in Icc (-L) L, (T x-U x)^2 ∂μ) := by
  apply fold_curvature _ h ht
  exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => (abs_le.mpr hx).trans hl

end Wits.Gaussian.V14.Outer
