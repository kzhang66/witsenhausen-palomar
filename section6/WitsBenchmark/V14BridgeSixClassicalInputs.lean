/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSixAlignedTransport

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

variable {Y : ℝ → ℝ} {D : Bool → Fin 6 → Set ℝ} {image : Fin 12 → Set ℝ} {step : Fin 12 → ℝ}

def offStrip (T Y : ℝ → ℝ) := (mid \ moved Y).indicator (firstError T)

/-- The hypotheses on the branches. No action bound or integrated cost
estimate for the reference/optimal mixed pair is included. -/
structure BranchData (T Y : ℝ → ℝ) (D : Bool → Fin 6 → Set ℝ)
    (image : Fin 12 → Set ℝ) (step : Fin 12 → ℝ) : Prop where
  cover : Cover Y D
  translations : Translations Y image step
  off : Bound classical.source (offStrip T Y) 1.47e-9
  maps : ∀ᵐ x ∂classical.source, x ∈ mid →
    Y x ∈ mid \ moved Y ∧ |I94 x-I94 (Y x)| ≤ 0.04*|x-Y x|
  ranges : ∀ᵐ x ∂classical.source, x ∈ mid →
    |I94 x| ≤ 46 ∧ |T (Y x)| ≤ 46 ∧ (x ≠ Y x →
    |I94 x-T x| ≤ 10 ∧ |T x-T (Y x)| ≤ 10 ∧
    R (classical.fit T) (T x) ≤ 1.5^2 ∧ R (classical.fit T) (T (Y x)) ≤ 1.5^2)

theorem Cover.displacement (H : Cover Y D) :
    Integrable (fun x => (x-Y x)^2) classical.source := by
  have hi := (H.budgets.2.1.const_mul (1.19e-4:ℝ))
  apply hi.mono' ((measurable_id.sub H.meas).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs,sq]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  change |x - Y x| ≤ 1.19e-4
  by_cases h : x = Y x
  · rw [sub_eq_zero.mpr h,abs_zero];norm_num
  obtain ⟨s,i,_,hh⟩ := H.moves _ h
  exact hh.trans (by fin_cases i <;> norm_num [width,Matrix.cons_val])

theorem BranchData.toCenter (B : BranchData T Y D image step) (ht : T ∈ classical.canonical) :
    Center T Y D := by
  let g := mid.indicator (offStrip T Y ∘ Y)
  let e := fun x => aligned T Y x - g x
  have hm : Measurable g := (B.off.meas.comp B.cover.meas).indicator mid_meas
  have hi : Integrable (fun x => g x^2) classical.source := by
    apply (integrable_const (122^2:ℝ)).mono' (hm.pow_const _).aestronglyMeasurable
    filter_upwards [B.ranges,B.maps] with x hx hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold g
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h,Function.comp_apply,offStrip,indicator_of_mem (hy h).1,firstError]
      exact (abs_sub _ _).trans (by linarith only [(hx h).2.1,reference_bound (Y x)])
    rw [indicator_of_notMem h,abs_zero];norm_num
  have hg : Bound classical.source g (Real.sqrt 2.001*1.47e-9) := by
    refine ⟨hm,hi,?_⟩
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2.001)]
    exact (transfer B.translations B.off.int hi).trans
      (mul_le_mul_of_nonneg_left B.off.sq (by norm_num))
  have he : Measurable e :=
    ((reference_meas.sub (ht.1.sig.comp B.cover.meas)).indicator mid_meas).sub hm
  have hl : ∀ᵐ x ∂classical.source, e x^2 ≤ 0.04^2*(x-Y x)^2 := by
    filter_upwards [B.maps] with x hx
    unfold e aligned g
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h,indicator_of_mem h,Function.comp_apply,
        offStrip,indicator_of_mem (hx h).1,firstError,sub_sub_sub_cancel_right]
      simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx h).2 2
    rw [indicator_of_notMem h,indicator_of_notMem h,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hsq := B.cover.displacement
  have hei : Integrable (fun x => e x ^ 2) classical.source := by
    apply (hsq.const_mul (0.04^2:ℝ)).mono' (he.pow_const _).aestronglyMeasurable
    filter_upwards [hl] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  have hb : Bound classical.source e (0.04*Real.sqrt (∫ x, (x-Y x)^2 ∂classical.source)) := by
    refine ⟨he,hei,?_⟩
    rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),← integral_const_mul]
    exact integral_mono_ae hei (hsq.const_mul _) hl
  refine ⟨B.cover,?_,B.ranges⟩
  have h := rms_triangle hg hb (by positivity) (by positivity)
  rwa [show (fun x => g x+e x) = aligned T Y by funext x;unfold e;ring] at h

theorem from_branches (ht : T ∈ classical.canonical)
    (B : BranchData T Y D image step) :
    rms classical.source (firstError T) < 1.3e-4 ∧
    rms Reference.law (secondError T (classical.fit T)) < 1.7e-4 ∧
    rms Reference.law (obsDiff (classical.fit T)) < 1.34e-7 :=
  actions ht (B.toCenter ht)
end Wits.Gaussian.V14.ClassicalBounds
