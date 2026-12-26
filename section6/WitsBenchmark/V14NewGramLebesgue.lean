/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open Set Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
private theorem endpoint {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Ioo (0:ℝ) x, 0 ≤ g t) (h0 : f 0 = 0) : 0 ≤ f x := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g hx
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
  have h := hp t ht
  rw [e,h0,sub_zero,sub_zero,le_div_iff₀ hx,zero_mul] at h
  exact h

private def gap (x : ℝ) := sin x - x * cos x
private def remainder (x : ℝ) := gap x - x^2 / 3 * sin x
private theorem gap_d (t : ℝ) : HasDerivAt gap (t * sin t) t := by
  unfold gap
  convert (hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t)) using 1
  ring

private theorem rem_d (t : ℝ) : HasDerivAt remainder (t/3 * gap t) t := by
  unfold remainder
  convert (gap_d t).sub (((hasDerivAt_pow 2 t).div_const 3).mul (hasDerivAt_sin t)) using 1
  unfold gap
  norm_num
  ring

private theorem gap_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ π/2) : 0 ≤ gap x := by
  refine endpoint hx gap_d (fun t ht => ?_) (by simp [gap])
  exact mul_nonneg ht.1.le (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])).le

private theorem rem_pos {x : ℝ} (hx : 0 < x) (hu : x ≤ π/2) : 0 ≤ remainder x := by
  refine endpoint hx rem_d (fun t ht => ?_) (by simp [remainder,gap])
  exact mul_nonneg (div_nonneg ht.1.le (by norm_num)) (gap_pos ht.1 (ht.2.le.trans hu))

/-- Cubic correction for the cotangent on the full half interval. -/
theorem cot_upper {x : ℝ} (hx : 0 < x) (hu : x ≤ π/2) :
    cot x ≤ 1/x - x/3 - x^3/45 := by
  have h : 0 ≤ remainder x - x^4/45 * sin x := by
    apply endpoint (f := fun t => remainder t - t^4/45 * sin t)
      (g := fun t => t/3 * remainder t + t^3/45 * gap t) hx
    · intro t
      convert (rem_d t).sub (((hasDerivAt_pow 4 t).div_const 45).mul (hasDerivAt_sin t)) using 1
      unfold remainder gap
      norm_num
      ring
    · intro t ht
      have b := ht.1
      exact add_nonneg (mul_nonneg (by positivity) (rem_pos b (ht.2.le.trans hu)))
        (mul_nonneg (by positivity) (gap_pos b (ht.2.le.trans hu)))
    · simp [remainder,gap]
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith)
  rw [cot_eq_cos_div_sin,div_le_iff₀ hs]
  unfold remainder gap at h
  field_simp
  linarith only [h]

private theorem chord {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ π/4) :
    y * (√2 / 2) ≤ π/4 * sin y := by
  rcases hy.eq_or_lt with e|h
  · subst y; simp
  rcases hu.eq_or_lt with e|u
  · rw [e,sin_pi_div_four]
  let f : ℝ → ℝ := fun t => sin t/t
  let g : ℝ → ℝ := fun t => (cos t*t-sin t*1)/t^2
  have d (t : ℝ) (ht : y ≤ t) : HasDerivAt f (g t) t :=
    (hasDerivAt_sin t).div (hasDerivAt_id' t) (ne_of_gt (h.trans_le ht))
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g u
    (fun v hv => (d v hv.1).continuousAt.continuousWithinAt) (fun v hv => d v hv.1.le)
  have hg := gap_pos (h.trans ht.1) (by linarith [ht.2])
  unfold gap at hg
  have h' : g t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hg]) (sq_nonneg _)
  rw [e,div_le_iff₀ (sub_pos.mpr u),zero_mul,sub_nonpos] at h'
  unfold f at h'
  rw [sin_pi_div_four,div_le_div_iff₀ (by positivity) h] at h'
  linarith only [h']

theorem sine_parabola {a : ℝ} (h : a ∈ Icc (0:ℝ) 1) :
    sin (π*a) ≤ 4*a*(1-a) := by
  let y := |π*a-π/2| / 2
  have h₀ := mul_nonneg pi_pos.le h.1
  have h₁ : π*a ≤ π := (mul_le_mul_of_nonneg_left h.2 pi_pos.le).trans_eq (mul_one _)
  have hy : y ≤ π/4 := by
    unfold y
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
    constructor <;> linarith
  have ch := chord (by unfold y; positivity) hy
  have c2 := pow_le_pow_left₀ (by unfold y; positivity) ch 2
  rw [mul_pow,div_pow (√2) 2,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),mul_pow] at c2
  have sq : y^2 = (π*a-π/2)^2/4 := by
    unfold y
    rw [div_pow,sq_abs]
    norm_num
  rw [sq] at c2
  have cs := cos_two_mul' y
  rw [show 2*y = |π*a-π/2| by unfold y;ring,cos_abs,cos_sub_pi_div_two] at cs
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pi_pos)
  rw [cs]
  linarith only [c2,congrArg (fun z : ℝ => π^2*z) (sin_sq_add_cos_sq y)]

end Wits.Gaussian.V14.Interpolation
