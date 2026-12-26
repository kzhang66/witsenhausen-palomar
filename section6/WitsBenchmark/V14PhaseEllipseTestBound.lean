/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseTesting
public import WitsBenchmark.V14PhaseEllipseStripQuadrature
public import WitsBenchmark.V14PhaseEllipseStripKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {u y h H : ℝ} {f g : ℝ → ℝ} {F : ℂ → ℂ}

theorem StripBound.real_size (h : StripBound F u) (hf : ∀ y : ℝ, F y = (f y:ℂ))
    (y : ℝ) : |f y| ≤ shifts u y := by
  have hh := h.major y (by norm_num)
  rwa [hf,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re] at hh

theorem StripBound.real_cont (h : StripBound F u) (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    Continuous f := by
  have hc : Continuous (fun x : ℝ => F x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ContinuousAt.comp (g:=F) (f:=Complex.ofReal) (h.analytic _ (by norm_num)).continuousAt
      Complex.continuous_ofReal.continuousAt
  have hh : Continuous (fun x : ℝ => (F x).re) := Complex.continuous_re.comp hc
  simpa only [hf,Complex.ofReal_re] using hh

theorem real_test_bound (hu : |u| ≤ 45) (hh : |h| ≤ 45) (hH : |H| ≤ columnMax y)
    (q : Bool) : |kernelReal q h y u * H| ≤ shifts u y := by
  have h₁ : 91*scaleInterior u y ≤ 252*(1+|y-u|)*(gauss (y-u)*1.005) := by
    have hp := bell_positive (y-u)
    unfold scaleInterior
    linarith only [hp,mul_nonneg hp.le (abs_nonneg (y-u))]
  rw [abs_mul]
  exact (mul_le_mul ((kernelReal_abs hu hh y q).trans h₁) hH (abs_nonneg _)
    (le_trans (abs_nonneg _) ((kernelReal_abs hu hh y q).trans h₁))).trans
      (shifts_bound (hu.trans (by norm_num)) y)

theorem real_end_bound (hu : |u| ≤ 45) (hh : |h| ≤ 45) (y : ℝ) :
    |forceFactor u y h*gauss (y-u)| ≤ shifts u y := by
  have he := endpointFactor_size (h:=h) (z:=y)
    (by rw [Complex.norm_real,Real.norm_eq_abs];linarith only [hh]) (by norm_num) hu
  have h₁ : |forceFactor u y h| ≤ 252*(1+|y-u|)*columnMax y := by
    rw [←Real.norm_eq_abs,←Complex.norm_real,forceFactor]
    push_cast
    rw [Complex.ofReal_re] at he
    exact he
  rw [abs_mul,abs_of_pos (bell_positive _)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (bell_positive (y-u)).le
  have h₃ := mul_nonneg ((abs_nonneg _).trans h₁) (bell_positive (y-u)).le
  refine h₂.trans (le_trans ?_ (shifts_bound (hu.trans (by norm_num)) y))
  linarith only [h₃]

theorem complete_observation (hu : |u| ≤ 45) (hs : StripBound F u)
    (hf : ∀ y : ℝ, F y = (f y:ℂ)) (hg : Continuous g) (hG : ∀ y, |g y| ≤ shifts u y)
    (hb : ∀ y, |y| ≤ 57 → |f y-g y| ≤ (1/10^11)*scaleInterior u y) :
    |observe f - observe g| < 1/10^9 ∧
    |observe f - ∫ y, g y| < 1/10^9 := by
  refine ⟨observed_change hb,(abs_sub_le _ (∫ y, f y) _).trans_lt ?_⟩
  have hh := integral_transfer hu (hs.real_cont hf) hg (hs.real_size hf) hG hb
  exact (add_lt_add (hs.integral hu hf) hh).trans_le (by norm_num)

end Ellipse

end Wits.Gaussian.V14.Phase
