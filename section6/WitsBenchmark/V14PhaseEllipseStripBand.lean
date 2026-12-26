/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseShifts
public import WitsBenchmark.V13EndPathABBand

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow V13.Discrete
namespace Ellipse

variable {u : ℝ} {F : ℂ → ℂ}

theorem shifts_decay (u x : ℝ) : shifts u x ≤ decayMax u * Real.exp (-(x^2/4)) := by
  rw [shifts,decayMax,mul_assoc (4*10^12) _ (Real.exp _),add_mul]
  have h (t) : polyMajor t x ≤ (600000*Real.exp (t^2))*Real.exp (-(x^2/4)) :=
    le_trans (by linarith only [poly_nonneg t x]) (poly_decay t x)
  exact mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) (by norm_num)

structure StripBound (F : ℂ → ℂ) (u : ℝ) : Prop where
  analytic : ∀ z : ℂ, |z.im| ≤ 0.084 → AnalyticAt ℂ F z
  major : ∀ z : ℂ, |z.im| ≤ 0.084 → ‖F z‖ ≤ shifts u z.re

theorem StripBound.band (h : StripBound F u) :
    Band F (1/0.084) (10^18) (decayMax u) where
  large := by norm_num
  pos := by norm_num
  decay := by unfold decayMax;positivity
  analytic := by
    intro x t ht
    rw [one_div_one_div] at ht
    exact h.analytic (yStrip x t) (by rwa [(yStrip_values _ _).2])
  tail := by
    intro x t ht
    rw [one_div_one_div] at ht
    have he := h.major (yStrip x t) (by rwa [(yStrip_values _ _).2])
    rw [(yStrip_values _ _).1] at he
    exact he.trans (shifts_decay u x)
  bound := by
    intro t ht
    rw [one_div_one_div] at ht
    have hc : Continuous (fun x : ℝ => F (yStrip x t)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have hx : ContinuousAt (fun s : ℝ => yStrip s t) x := by unfold yStrip;fun_prop
      exact ContinuousAt.comp (f:=fun s : ℝ => yStrip s t) (g:=F)
        (h.analytic _ (by rwa [(yStrip_values _ _).2])).continuousAt hx
    have he : ∀ᵐ x ∂volume, ‖F (yStrip x t)‖ ≤ shifts u x := by
      refine ae_of_all _ fun x => ?_
      simpa only [(yStrip_values x t).1] using
        h.major (yStrip x t) (by rwa [(yStrip_values _ _).2])
    have hi := (shifts_integral u).1
    have hh := hi.mono' hc.aestronglyMeasurable he
    exact ⟨hh,(integral_mono_ae hh.norm hi he).trans (shifts_integral u).2⟩

end Ellipse

end Wits.Gaussian.V14.Phase
