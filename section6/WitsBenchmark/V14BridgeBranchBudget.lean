/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeLiftDensity
public import WitsBenchmark.V14BridgeResidualRegularity
public import WitsBenchmark.V14BridgeCleanActions
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

theorem off_tight {d : Fin 12 → ℝ} {g : ℝ → ℝ} (ht : T ∈ classical.canonical) (hd : narrow d)
    (hg : Bound classical.source g (5.8e-11))
    (he : ∀ᵐ x ∂classical.source, x ∈ mid \ moved (align d) →
        |I94 x-T x| ≤ |g x| + (1.4e-9) + farCharge x) :
    Bound classical.source (offStrip T (align d)) 1.47e-9 := by
  have hg' : Bound classical.source (fun x => |g x|) (5.8e-11) :=
    ⟨hg.meas.abs,by simpa only [sq_abs] using hg.int,by simpa only [sq_abs] using hg.sq⟩
  have hc : Bound classical.source (fun _ => (1.4e-9:ℝ)) (1.4e-9) :=
    ⟨measurable_const,integrable_const _,by simp [Measure.real]⟩
  have hb := ((hg'.add hc (by norm_num) (by norm_num)).add far_bound (by norm_num) (by norm_num))
  have hf : Measurable (offStrip T (align d)) :=
    (reference_meas.sub ht.1.sig).indicator (mid_meas.diff (covers hd).moved_meas)
  have hi : ∀ᵐ x ∂classical.source, (offStrip T (align d) x)^2 ≤
      (|g x| + (1.4e-9) + farCharge x)^2 := by
    filter_upwards [he] with x hx
    by_cases h : x ∈ mid \ moved (align d)
    · rw [offStrip,indicator_of_mem h,firstError,←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx h) 2
    rw [offStrip,indicator_of_notMem h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have hint : Integrable (fun x => offStrip T (align d) x ^ 2) classical.source := by
    apply hb.int.mono' (hf.pow_const _).aestronglyMeasurable
    filter_upwards [hi] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact ⟨hf,hint,(integral_mono_ae hint hb.int hi).trans (hb.sq.trans (by norm_num))⟩

/-- A remaining comparison between two explicitly specified polynomials
    on each correctly matched branch. T does not appear in this test. -/
def polyCheck (θ : ℝ) (v : Fin 14 → ℝ) (l : ℝ → Fin 13) : Prop :=
  ∀ᵐ x ∂classical.source, x ∈ mid \ moved (align (offset θ v)) →
    |I94 x-realSignal θ (l x) x| ≤ 1.4e-9 + farCharge x

theorem reduced_actions (ht : T ∈ classical.canonical) (hl : labelsOk θ v l)
    (hm : Measurable l) (hp : polyCheck θ v l)
    (hθ : |θ-pinned| < 9.685e-10)
    (hs : Fine.size (Vcost θ v) (Wcost T θ v l) ≤ 2.344e-12) :
    narrow (offset θ v) ∧ clean T (offset θ v) ∧ conclusion T := by
  have hθ' := hθ.le.trans (by norm_num : (9.685e-10:ℝ) ≤ 1.02e-9)
  have hd := narrow_for_phase hθ' hs
  have hq := integrated_lift hθ' hs hl hm
  obtain ⟨ha,hi⟩ := residual_regular ht θ v hm
  have hw : Bound classical.source (residualD T θ v l) 2.344e-12 := by
    refine ⟨ha,hi,?_⟩
    have he : Wcost T θ v l ^ 2 = ∫ x, residualD T θ v l x ^ 2 ∂classical.source :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    rw [← he]
    exact (le_add_of_nonneg_left (sq_nonneg (Vcost θ v))).trans (Real.sqrt_le_iff.mp hs).2
  have hg := (hw.add hq (by norm_num) (by norm_num)).weaken
    (b:=5.8e-11) (by norm_num) (by norm_num)
  have hc : clean T (offset θ v) := by
    apply off_tight ht hd hg
    filter_upwards [hp] with x hx
    intro h
    rw [residualD,adjustment,indicator_of_mem h.1,indicator_of_mem h.1,raised,
      sub_add_eq_sub_sub,sub_add_cancel,abs_sub_comm (T x)]
    linarith only [abs_sub_le (I94 x) (realSignal θ (l x) x) (T x),hx h]
  exact ⟨hd,hc,actions_from_clean ht hd hc⟩

end Wits.Gaussian.V14.Inward.Arc
