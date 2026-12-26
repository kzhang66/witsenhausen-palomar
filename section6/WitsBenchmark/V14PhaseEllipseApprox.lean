/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseIntegral_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

variable {F : ℂ → ℂ} {B : ℝ}

theorem circle_radius (t : ℝ) : ‖jouk (circle6 t)‖ ≤ 3.1 := by
  rw [jouk,norm_div]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_inv,circle_norm]
  norm_num

theorem approximate (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P, Expansion P ∧ ∀ z : ℂ, ‖z‖ ≤ 3.1 → ‖F z - P z‖ < δ := by
  let R : NNReal := ⟨3.5,by norm_num⟩
  let r : NNReal := ⟨3.2,by norm_num⟩
  let p := cauchyPowerSeries F 0 R
  have hR : 0 < R := show (0:ℝ)<3.5 by norm_num
  have hr : (r:ENNReal) < R := ENNReal.coe_lt_coe.mpr (show (3.2:ℝ) < 3.5 by norm_num)
  have hp := DifferentiableOn.hasFPowerSeriesOnBall (R:=R) hf hR
  obtain ⟨N,hN⟩ := (Metric.tendstoUniformlyOn_iff.mp (hp.tendstoUniformlyOn hr) δ hδ).exists
  refine ⟨p.partialSum N,?_,?_⟩
  · have he : p.partialSum N = (fun z => ∑ k ∈ Finset.range N, z^k * p.coeff k) := by
      funext z
      simp only [FormalMultilinearSeries.partialSum,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul]
    rw [he]
    exact power_series _ _
  intro z hz
  have hz' : z ∈ Metric.ball (0:ℂ) r := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hz.trans_lt (show (3.1:ℝ)<3.2 by norm_num)
  have hh := hN z hz'
  rw [zero_add,dist_eq_norm] at hh
  exact hh

theorem finite_approx (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle6 t))‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ (N : ℕ) (a : ℕ → ℂ),
      (∀ k < M+N, ‖a k‖ ≤ 2*(B+δ)*((6:ℝ)⁻¹)^k) ∧
      (∀ z : ℂ, ‖z‖ ≤ 3.1 → ‖F z - ∑ k ∈ Finset.range (M+N), a k*T k z‖ < δ) := by
  obtain ⟨P,hP,hE⟩ := approximate hf hδ
  obtain ⟨N,a,ha⟩ := longer hP
  have he := ha (M+N) (by omega)
  have hh (t : ℝ) : ‖P (jouk (circle6 t))‖ ≤ B+δ := by
    refine (norm_le_norm_add_norm_sub (F (jouk (circle6 t))) _).trans ?_
    exact add_le_add (hb t) (hE _ (circle_radius t)).le
  exact ⟨N,a,fun _ hk => coefficient he hh hk,fun z hz => by rw [←he];exact hE z hz⟩

end Ellipse

end Wits.Gaussian.V14.Phase
