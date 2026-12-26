/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseCompare_M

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

variable {a b c x y u A J : ℝ} {Z U : ℂ}

theorem scaled_kernel (hJ : J ≤ 4.53) (hc : |c| ≤ 50)
    (hx : |c| ≤ |Z.re|+9.5) (hy : |Z.im| ≤ 13.3) (ha : |y-A| ≤ 29)
    (hu : |u-A| ≤ 0.20) (hz : ‖U-(A:ℂ)‖ ≤ 1.81)
    (hs : 0.8*sourcePdf c < sourcePdf x) :
    J*sourceEnvelope Z*kernelEnvelope y U ≤
      0.05*Real.exp 88 * (sourcePdf x * gauss (y-u)) := by
  have hp (d) : 0 < gauss d := mul_pos norm_pos (Real.exp_pos _)
  have he : 0 < sourceEnvelope Z := mul_pos (div_pos norm_pos (by norm_num)) (Real.exp_pos _)
  have hk : 0 < kernelEnvelope y U := mul_pos (hp _) (Real.exp_pos _)
  calc
    _ ≤ 4.53*(Real.exp sourceInflation*sourcePdf c)*
        (Real.exp likelihoodInflation*gauss (y-u)) := by
      exact mul_le_mul (mul_le_mul hJ (source_compare hc hx hy) he.le (by norm_num))
        (signal_compare ha hu hz) hk.le
        (mul_nonneg (by norm_num) (mul_pos (Real.exp_pos _) (sourcePdf_pos c)).le)
    _ = (4.53*Real.exp sourceInflation*Real.exp likelihoodInflation) *
        (sourcePdf c * gauss (y-u)) := by ring
    _ ≤ (0.04*Real.exp 88)*(sourcePdf c * gauss (y-u)) :=
      mul_le_mul_of_nonneg_right combined_inflation.le
        (mul_pos (sourcePdf_pos c) (hp _)).le
    _ = 0.05*Real.exp 88*((0.8*sourcePdf c)*gauss (y-u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hs.le (hp _).le) (by positivity)

theorem from_slice {f : ℝ → ℝ} {l M : ℝ} (hM : 0 < M)
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (ha : a ≤ l) (hb : l+0.1 ≤ b)
    (hs : ∀ x ∈ Icc l (l+0.1), M ≤ 0.05*Real.exp 88*f x) :
    M < Real.exp 88 * ∫ x in a..b, f x := by
  have hl : l ≤ l+0.1 := by linarith
  have h₁ := intervalIntegral.integral_mono_on (μ:=volume) hl
    (f:=fun _ => M) (g:=fun x => 0.05*Real.exp 88*f x)
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _) hs
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at h₁
  have h₂ := intervalIntegral.integral_mono_interval ha hl hb
    (show 0 ≤ᵐ[volume.restrict (Ioc a b)] f from Filter.Eventually.of_forall hp)
    (hf.intervalIntegrable _ _)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Real.exp_pos 88).le,hM]

theorem integrated_compare
    {p : ℝ → ℝ} (hp : Continuous p) (ha : -50 ≤ a) (hb : b ≤ 50)
    (hl : 0.1 ≤ b-a) (hJ : (b-a)/2 ≤ 4.53)
    (hr : Z.re ∈ Icc (a-9.5) (b+9.5)) (hi : |Z.im| ≤ 13.3)
    (hy : |y-A| ≤ 29) (hz : ‖U-(A:ℂ)‖ ≤ 1.81)
    (hu : ∀ x ∈ Icc a b, |p x-A| ≤ 0.20) :
    (b-a)/2 * sourceEnvelope Z * kernelEnvelope y U <
      Real.exp 88 * ∫ x in a..b, sourcePdf x*gauss (y-p x) := by
  obtain ⟨c,hc,_,hr',l,h₁,h₂,h₃⟩ := slice ha hb hl
  have hg (d) : 0 < gauss d := mul_pos norm_pos (Real.exp_pos _)
  have hj : 0 < (b-a)/2 := by linarith only [hl]
  have hm : 0 < (b-a)/2 * sourceEnvelope Z * kernelEnvelope y U :=
    mul_pos (mul_pos hj (mul_pos (div_pos norm_pos (by norm_num)) (Real.exp_pos _)))
      (mul_pos (hg _) (Real.exp_pos _))
  refine from_slice hm (f:=fun x => sourcePdf x*gauss (y-p x)) ?_
    (fun x => (mul_pos (sourcePdf_pos x) (hg _)).le) h₁ h₂ ?_
  · unfold sourcePdf sourceShape gauss
    fun_prop
  intro x hx
  exact scaled_kernel hJ (abs_le.mpr ⟨ha.trans hc.1,hc.2.trans hb⟩)
    (hr' _ hr) hi hy (hu _ ⟨h₁.trans hx.1,hx.2.trans h₂⟩) hz (h₃ _ hx)

end Ellipse

end Wits.Gaussian.V14.Phase
