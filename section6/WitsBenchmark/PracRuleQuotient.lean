/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleDecay_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}

theorem quotient_major (h : Cloud m u) (hz : |z.im| ≤ 24) :
    ‖mode m u 1 z ^ 2 / mode m u 0 z‖ ≤ bulk m u z*135200 := by
  rw [norm_div,norm_pow]
  by_cases ha : mode m u 0 z = 0
  · rw [ha,norm_zero,div_zero]
    exact mul_nonneg (bulk_nn _ _ _) (by norm_num)
  have hh := (mode_lower h hz).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [div_le_iff₀ (norm_pos_iff.mpr ha)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (mode_le h 1 z) 2).trans
    (by linarith only [mul_le_mul_of_nonneg_left hh (bulk_nn m u z)])

theorem cost_major (h : Cloud m u) (hz : |z.im| ≤ 24) :
    ‖analyticCost m u z‖ ≤ ‖common z‖ * bulk m u z * 140000 := by
  rw [analyticCost,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  linarith only [mode_le h 2 z,quotient_major h hz,bulk_nn m u z]

theorem mass_major (h : Cloud m u) (z : ℂ) :
    ‖analyticMass m u z‖ ≤ ‖common z‖ * bulk m u z := by
  rw [analyticMass,norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [pow_zero,mul_one] using mode_le h 0 z)
    (norm_nonneg _)

theorem imag_disk {w : ℂ} (hw : w ∈ Metric.closedBall (t:ℂ) 24) : |w.im| ≤ 24 := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hw
  simpa using (Complex.abs_im_le_norm _).trans hw

theorem mode_diff (m u : ι → ℝ) (k : ℕ) : Differentiable ℂ (mode m u k) := by
  unfold mode wave phasor
  fun_prop

theorem common_diff : Differentiable ℂ common := by
  unfold common
  fun_prop

theorem mass_diff (m u : ι → ℝ) : Differentiable ℂ (analyticMass m u) :=
  common_diff.mul (mode_diff m u 0)

theorem cost_disk (h : Cloud m u) (t : ℝ) :
    DifferentiableOn ℂ (analyticCost m u) (Metric.closedBall (t:ℂ) 24) := by
  by_cases ha : ∃ i, m i ≠ 0
  · exact common_diff.differentiableOn.mul ((mode_diff m u 2).differentiableOn.sub
      (((mode_diff m u 1).differentiableOn.pow 2).div (mode_diff m u 0).differentiableOn
        fun _ hw => denominator_nonzero h ha (imag_disk hw)))
  push_neg at ha
  have he : analyticCost m u = fun _ => 0 := by
    funext z
    simp [analyticCost,mode,wave,ha]
  rw [he]
  exact differentiableOn_const _

end Wits.Gaussian.Reference.Rule
