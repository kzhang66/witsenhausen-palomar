/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSixNoiseMotion
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

variable {Y : ℝ → ℝ} {D : Bool → Fin 6 → Set ℝ} {a b : ℝ}
def envelope (T Y : ℝ → ℝ) (a b x : ℝ) :=
  a*|aligned T Y x| + (moved Y).indicator (fun _ => b) x

theorem Center.envelope_bound (H : Center T Y D) (ht : T ∈ classical.canonical)
    (ha : 0 < a) (hb : 0 < b) :
    Bound classical.source (envelope T Y a b) (a*2.1e-9+b*1.261e-5) := by
  have hd := H.delta ht
  have h1 : Bound classical.source (fun x => a*|aligned T Y x|) (a*2.1e-9) := by
    refine ⟨measurable_const.mul hd.meas.abs,?_,?_⟩
    · simp_rw [mul_pow,sq_abs]
      exact hd.int.const_mul _
    simp_rw [mul_pow,sq_abs,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hd.sq (sq_nonneg _)
  have h2 : Bound classical.source ((moved Y).indicator (fun _ => b)) (b*1.261e-5) := by
    apply bound_mask measurable_const H.cover.moved_meas (integrable_const _)
    rw [setIntegral_const,smul_eq_mul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (H.cover.budgets.1.le.trans (by norm_num)) (sq_nonneg _)
  exact h1.add h2 (by positivity) (by positivity)

theorem masked_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} {I : Set Ω} (hi : MeasurableSet I) (hb : Bound μ (I.indicator F) a) :
    (∫ x in I, F x ^ 2 ∂μ) ≤ a^2 := by
  rw [← integral_indicator hi,show I.indicator (fun x => (F x)^2) =
    (fun x => (I.indicator F x)^2) by funext x;by_cases h : x ∈ I <;> simp [h]]
  exact hb.sq

theorem Center.first (H : Center T Y D) (ht : T ∈ classical.canonical) :
    rms classical.source (firstError T) < 1.3e-4 := by
  have hi : MemLp I94 2 classical.source :=
    (memLp_two_iff_integrable_sq reference_meas.aestronglyMeasurable).mpr
      (signal_moment classical.source_moment.1 (reference_feasible classical)).1
  have hj : MemLp T 2 classical.source :=
    (memLp_two_iff_integrable_sq ht.1.sig.aestronglyMeasurable).mpr
      (signal_moment classical.source_moment.1 ht.1).1
  have hk : Integrable (fun x => (firstError T x)^2) classical.source :=
    (memLp_two_iff_integrable_sq (hi.sub hj).aestronglyMeasurable).mp (hi.sub hj)
  have hb := H.envelope_bound ht (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 10)
  have hm : (∫ x in mid, (firstError T x)^2 ∂classical.source) ≤
      (1*2.1e-9+10*1.261e-5)^2 := by
    rw [← integral_indicator mid_meas]
    apply le_trans _ hb.sq
    apply integral_mono_ae (hk.indicator mid_meas) hb.int
    filter_upwards [H.ranges] with x hx
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h,← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      unfold envelope aligned firstError
      rw [indicator_of_mem h,one_mul]
      by_cases hm : x ∈ moved Y
      · rw [indicator_of_mem hm]
        linarith only [((hx h).2.2 hm).1,abs_nonneg (I94 x-T (Y x))]
      have he : Y x = x := (not_ne_iff.mp hm).symm
      rw [indicator_of_notMem hm,add_zero,he]
    rw [indicator_of_notMem h]
    exact sq_nonneg _
  have he := masked_integral outside_meas (first_tail ht)
  unfold rms
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1.3e-4)).mpr
  rw [← integral_add_compl outside_meas hk]
  exact (add_le_add he hm).trans_lt (by norm_num)

theorem Center.row_bound (H : Center T Y D) (ht : T ∈ classical.canonical) :
    ∀ᵐ x ∂classical.source, x ∈ mid →
    (∫ z, compare T (classical.fit T) (x,z)^2 ∂noise) ≤ (envelope T Y 2400 13 x)^2 := by
  filter_upwards [H.ranges] with x hx
  intro h
  obtain ⟨h1,h2,h3⟩ := hx h
  change (∫ z, move T (T x) (I94 x) z ^ 2 ∂noise) ≤ _
  unfold envelope aligned
  rw [indicator_of_mem h]
  by_cases hm : x ∈ moved Y
  · rw [indicator_of_mem hm]
    obtain ⟨_,h4,h5,h6⟩ := h3 hm
    exact (joined ht h1 h2 h4 h5 h6).sq
  have he : Y x = x := (not_ne_iff.mp hm).symm
  rw [indicator_of_notMem hm,add_zero,he]
  rw [he] at h2
  rw [abs_sub_comm]
  exact (move_bound ht h2 h1).sq

theorem Center.movement (H : Center T Y D) (ht : T ∈ classical.canonical) :
    Bound Reference.law (compare T (classical.fit T)) 1.69e-4 := by
  let g := compare T (classical.fit T)
  have hm : Measurable g := by
    have hg := ht.1.recv
    have hs := ht.1.sig
    have hr := reference_meas
    unfold g compare executed;fun_prop
  have hi : Integrable (fun w => (g w)^2) Reference.law :=
    second_moment ht (feasible_cross ht)
  have hb := H.envelope_bound ht (by norm_num : (0:ℝ) < 2400) (by norm_num : (0:ℝ) < 13)
  let f := fun x => ∫ z, g (x,z)^2 ∂noise
  have hf : Integrable f classical.source := hi.integral_prod_left
  have hc : (∫ x in mid, f x ∂classical.source) ≤ (2400*2.1e-9+13*1.261e-5)^2 := by
    rw [← integral_indicator mid_meas]
    apply le_trans _ hb.sq
    apply integral_mono_ae (hf.indicator mid_meas) hb.int
    filter_upwards [H.row_bound ht] with x hx
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h];exact hx h
    rw [indicator_of_notMem h];exact sq_nonneg _
  have he : (∫ x in outside, f x ∂classical.source) ≤ (2.41e-9)^2 := by
    rw [show (∫ x in outside, f x ∂classical.source) =
      (∫ w in pairs, (g w)^2 ∂Reference.law) from (by_source hi).symm]
    exact masked_integral (show MeasurableSet pairs from measurable_fst outside_meas) (moving_tail ht)
  refine ⟨hm,hi,?_⟩
  rw [Reference.law,integral_prod _ hi]
  change (∫ x, f x ∂classical.source) ≤ _
  rw [← integral_add_compl outside_meas hf]
  exact (add_le_add he hc).trans (by norm_num)

/-- The three quoted action thresholds, without any of the old
per-piece RMS or shared-cost bounds as hypotheses. The
central geometry and the aligned-error estimate are hypotheses. -/
theorem actions (ht : T ∈ classical.canonical) (H : Center T Y D) :
    rms classical.source (firstError T) < 1.3e-4 ∧
    rms Reference.law (secondError T (classical.fit T)) < 1.7e-4 ∧
    rms Reference.law (obsDiff (classical.fit T)) < 1.34e-7 := by
  obtain ⟨h1,h2⟩ := H.observation ht
  have h := (H.movement ht).add h1 (by norm_num) (by norm_num)
  have he : (fun w => compare T (classical.fit T) w + obsDiff (classical.fit T) w) =
      secondError T (classical.fit T) := by
    funext w; unfold secondError compare obsDiff;ring
  rw [he] at h
  exact ⟨H.first ht,(h.rms_le (by norm_num)).trans_lt (by norm_num),h2⟩
end Wits.Gaussian.V14.ClassicalBounds
