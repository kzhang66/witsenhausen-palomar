/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndLevelShift

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

structure Band (F : ℂ → ℂ) (A B D : ℝ) : Prop where
  large : 1 ≤ A
  pos : 0 < B
  decay : 0 < D
  analytic : ∀ x t : ℝ, |t| ≤ 1/A → AnalyticAt ℂ F (x+t*I)
  tail : ∀ x t : ℝ, |t| ≤ 1/A → ‖F (x+t*I)‖ ≤ D * Real.exp (-(x^2/4))
  bound : ∀ t : ℝ, |t| ≤ 1/A → Integrable (fun x : ℝ => F (x+t*I)) ∧
    (∫ x : ℝ, ‖F (x+t*I)‖) ≤ B

theorem base_line (h : Band F A B D) : |(0:ℝ)| ≤ 1/A := by
  have ha := h.large
  rw [abs_zero]
  exact div_nonneg zero_le_one (by linarith)

theorem band_cont (h : Band F A B D) : Continuous (fun x : ℝ => F x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ha : AnalyticAt ℂ F x := by simpa using h.analytic x 0 (base_line h)
  exact ha.continuousAt.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto

theorem integrable_tilt (h : Band F A B D) (w : ℝ) (hc : |c| ≤ 1/A) :
    Integrable (fun x : ℝ => tilt F w (x+c*I)) := by
  have hf : Continuous (fun x : ℝ => tilt F w (x+c*I)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (tilt_analytic (h.analytic x c hc) w).continuousAt.tendsto.comp
      (show ContinuousAt (fun x : ℝ => (x:ℂ)+c*I) x by fun_prop).tendsto
  exact ((h.bound c hc).1.norm.const_mul (Real.exp (w*c))).mono'
    hf.aestronglyMeasurable (.of_forall fun x => (tilt_norm F w x c).le)

theorem segment_bound (hc : |c| ≤ 1/A) (hw : w*c ≤ 0) {y : ℝ} (hy : y ∈ [[0,c]]) :
    |y| ≤ 1/A ∧ w*y ≤ 0 := by
  have h₁ := abs_le.mp hc
  rw [mem_uIcc] at hy
  rcases hy with ⟨h₂,h₃⟩|⟨h₂,h₃⟩
  · refine ⟨by rw [abs_of_nonneg h₂];exact h₃.trans h₁.2,?_⟩
    rcases le_total w 0 with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg h h₂
    · exact (mul_le_mul_of_nonneg_left h₃ h).trans hw
  · refine ⟨by rw [abs_of_nonpos h₃];linarith [h₁.1],?_⟩
    rcases le_total w 0 with h|h
    · exact (mul_le_mul_of_nonpos_left h₂ h).trans hw
    · exact mul_nonpos_of_nonneg_of_nonpos h h₃

theorem slide (h : Band F A B D) (hc : |c| ≤ 1/A) (hw : w*c ≤ 0) :
    (∫ x : ℝ, tilt F w x) = ∫ x : ℝ, tilt F w (x+c*I) := by
  apply shift (D:=D) _ _ _ (integrable_tilt h w hc)
  · intro z hz
    apply tilt_analytic
    simpa only [Complex.re_add_im] using h.analytic z.re z.im (segment_bound hc hw hz).1
  · intro x y hy
    obtain ⟨hs,ht⟩ := segment_bound hc hw hy
    rw [tilt_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ht)).trans
      (h.tail x y hs)
  · simpa using integrable_tilt h w (base_line h)

theorem damp (h : Band F A B D) (hc : |c| ≤ 1/A) (hw : w*c ≤ 0) :
    ‖∫ x : ℝ, tilt F w x‖ ≤ B * Real.exp (w*c) := by
  rw [slide h hc hw]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [tilt_norm]
  rw [integral_const_mul,mul_comm B]
  exact mul_le_mul_of_nonneg_left (h.bound c hc).2 (Real.exp_pos _).le

end Wits.Gaussian.V13.Discrete
