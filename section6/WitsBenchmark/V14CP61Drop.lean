/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingNearChoice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving.Near
open Parameters Local Local.Low Trace Packet
set_option maxHeartbeats 14000000
set_option maxRecDepth 40000
set_option Elab.async false
variable {T f : ℝ → ℝ} {a q x t u : ℝ}

/-- There is no exceptional last point. The chart follows the left signal at the cut. -/
theorem slope_to_trace (h : Reach T f a q) (hx : x ∈ Icc 0 q) :
    leftSignal T (a+q) - sideValue T a q x ≤ 0.57*(q-x) := by
  let F (y : ℝ) := sideValue T a q (y-a)
  let I := Icc a (a+q)
  have mem (y : ℝ) (hy : y ∈ I) : y-a ∈ Icc 0 q := by
    constructor <;> linarith only [hy.1,hy.2]
  have H : ∀ y ∈ I, ∃ d : ℝ, HasDerivWithinAt (fun z => 0.57*z - F z) d I y ∧ 0 ≤ d := by
    intro y hy
    obtain ⟨G,hG,he,_,hd,hs⟩ := h.regular (y-a) (mem y hy)
    rw [add_sub_cancel] at hG he hd hs
    have hg : F =ᶠ[𝓝[I] y] G := by
      filter_upwards [self_mem_nhdsWithin,hs.filter_mono nhdsWithin_le_nhds] with z hz hsz
      have hl := h.slab (z-a) (mem z hz)
      dsimp only at hl
      rw [add_sub_cancel] at hl
      exact (hsz (mem z hz) (F z) hl.1 hl.2.2.1).symm
    have hG' : HasDerivWithinAt G (deriv G y) I y :=
      hG.differentiableAt.hasDerivAt.hasDerivWithinAt
    have hF : HasDerivWithinAt F (deriv G y) I y :=
      hG'.congr_of_eventuallyEq hg he.symm
    exact ⟨_,(((hasDerivAt_id' y).const_mul (0.57:ℝ)).hasDerivWithinAt.sub hF),
      by linarith only [hd]⟩
  choose! d hd hp using H
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a (a+q))
    (fun y hy => (hd y hy).continuousWithinAt) (fun y hy => (hd y (interior_subset hy)).mono interior_subset)
    (fun y hy => hp y (interior_subset hy))
  have h₀ := hm (show a+x ∈ I from ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
    (show a+q ∈ I from ⟨by linarith only [h.lower],le_rfl⟩) (by linarith only [hx.2])
  have h₁ : F (a+q)=leftSignal T (a+q) := by simp [F,sideValue]
  have h₂ : F (a+x)=sideValue T a q x := by simp [F]
  change 0.57*(a+x)-F (a+x) ≤ 0.57*(a+q)-F (a+q) at h₀
  rw [h₁,h₂] at h₀
  linarith only [h₀]

/-- Sharp decrease against staying at the old center given only the slope bound.
Approximate the integral by dyadic lower sums, preserving optimality at each knot. -/
theorem trace_credit (h : Reach T f a q) (hu : Opt 0.04 f (a+q) u)
    (ht : t ∈ Icc 0 q) :
    row 0.04 f (a+q) u + 0.08*t*(leftSignal T (a+q)-a) - 0.0228*t^2 ≤
      f a + 0.04*q^2 := by
  let F (x : ℝ) := sideValue T a q x
  let c (x : ℝ) := 0.08*x*(leftSignal T (a+q)-a) + 0.0228*(q-x)^2
  have estimate (n : ℕ) : ∀ y z : ℝ, 0 ≤ y → y ≤ z → z ≤ q →
      row 0.04 f (a+z) (F z) - 0.04*z^2 + c z ≤
      row 0.04 f (a+y) (F y) - 0.04*y^2 + c y + 0.0228*(1/2)^n*(z-y)^2 := by
    induction n with
    | zero =>
      intro y z hy hyz hz
      have h₁ : row 0.04 f (a+z) (F z) ≤ row 0.04 f (a+z) (F y) :=
        (h.slab z ⟨hy.trans hyz,hz⟩).1 (F y)
      have h₂ : leftSignal T (a+q)-F y ≤ 0.57*(q-y) :=
        slope_to_trace h ⟨hy,hyz.trans hz⟩
      unfold row at h₁ ⊢
      unfold c
      rw [pow_zero]
      linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hyz)]
    | succ n ih =>
      intro y z hy hyz hz
      have hl : y ≤ (y+z)/2 := by linarith only [hyz]
      have hr : (y+z)/2 ≤ z := by linarith only [hyz]
      have h₁ := ih _ _ hy hl (hr.trans hz)
      have h₂ := ih _ _ (hy.trans hl) hr hz
      rw [pow_succ (1/2:ℝ) n]
      linarith only [h₁,h₂]
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul (0.0228:ℝ)
  have he' := (he.mul_const ((q-(q-t))^2)).const_add
    (row 0.04 f (a+(q-t)) (F (q-t)) - 0.04*(q-t)^2 + c (q-t))
  have hm := ge_of_tendsto he' (show ∀ᶠ n : ℕ in atTop,
    row 0.04 f (a+q) (F q) - 0.04*q^2 + c q ≤
      row 0.04 f (a+(q-t)) (F (q-t)) - 0.04*(q-t)^2 + c (q-t) +
        0.0228*(1/2)^n*(q-(q-t))^2 from
    .of_forall (fun n => estimate n _ _ (by linarith only [ht.2]) (by linarith only [ht.1]) le_rfl))
  have h₁ := hu (F q)
  have h₂ : row 0.04 f (a+(q-t)) (F (q-t)) ≤ row 0.04 f (a+(q-t)) a :=
    (h.slab (q-t) ⟨by linarith only [ht.2],by linarith only [ht.1]⟩).1 a
  unfold c at hm
  unfold row at hm h₁ h₂ ⊢
  linarith only [hm,h₁,h₂]

theorem trace_square (h : Reach T f a q) (hu : Opt 0.04 f (a+q) u) :
    f u + 0.04*(u-(a+q))^2 + 4/57*(leftSignal T (a+q)-a)^2 ≤
      f a + 0.04*q^2 := by
  have hw := h.slab q ⟨by linarith only [h.lower],le_rfl⟩
  simp only [sideValue,if_true] at hw
  have h₀ : 100*(leftSignal T (a+q)-a)/57 ∈ Icc 0 q := by
    constructor <;> linarith only [hw.2.1,hw.2.2.2.1,h.lower]
  have h₁ := trace_credit h hu h₀
  unfold row at h₁
  linarith only [h₁]
end Wits.Gaussian.V14.Saving.Near
