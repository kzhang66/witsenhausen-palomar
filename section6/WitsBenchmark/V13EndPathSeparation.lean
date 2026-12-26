/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathNear

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

theorem bell_positive (t : ℝ) : 0 < gauss t := mul_pos norm_pos (Real.exp_pos _)

theorem bell_mono {s t : ℝ} (hle : |s| ≤ |t|) : gauss t ≤ gauss s :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [sq_le_sq.mpr hle])) norm_pos.le

theorem radial_decrease {z b D₀ : ℝ} (hz : z ≤ 2.15) (hD : 5.5 ≤ D₀) (hd : D₀ ≤ b) :
    gauss (b-z) ≤ gauss (D₀-z) ∧
    (b+0.66)*gauss (b-z) ≤ (D₀+0.66)*gauss (D₀-z) := by
  have he : 0 ≤ D₀-z := by linarith
  have hb : 0 ≤ b-z := by linarith
  refine ⟨bell_mono (by rw [abs_of_nonneg he,abs_of_nonneg hb];linarith),?_⟩
  let t := ((b-z)^2-(D₀-z)^2)/2
  have h₁ : b-D₀ ≤ t := by
    unfold t
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ b+D₀-2*z-2 by linarith)]
  have h₂ : gauss (D₀-z) = Real.exp t*gauss (b-z) := by
    unfold gauss;rw [mul_left_comm,←Real.exp_add]
    congr 2;unfold t;ring
  rw [h₂,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (bell_positive _).le
  have ht : b-D₀ ≤ Real.exp t-1 := by linarith [Real.add_one_le_exp t]
  nlinarith [mul_nonneg (show 0 ≤ D₀+0.66-1 by linarith)
    (show 0 ≤ Real.exp t-1 by linarith)]

theorem likelihood_lower {c z y u : ℝ} (hy : |y-c| ≤ z) (hu : |u-c| ≤ 0.66) :
    gauss (z+0.66) ≤ gauss (y-u) := by
  apply bell_mono
  refine le_trans ?_ (le_abs_self _)
  rw [show y-u = (y-c)-(u-c) by ring]
  exact (abs_sub _ _).trans (add_le_add hy hu)

theorem likelihood_upper {c z y u D₀ : ℝ} (hy : |y-c| ≤ z) (hz : z ≤ 2.15)
    (hD : 5.5 ≤ D₀) (hd : D₀ ≤ |u-c|) :
    gauss (y-u) ≤ gauss (D₀-z) ∧
    |u-c| *gauss (y-u) ≤ (D₀+0.66)*gauss (D₀-z) := by
  have hu : gauss (y-u) ≤ gauss (|u-c|-z) := by
    refine bell_mono ?_
    rw [abs_of_nonneg (show 0 ≤ |u-c|-z by linarith)]
    have he := abs_sub (y-c) (y-u)
    rw [show y-c-(y-u) = u-c by ring] at he
    linarith
  have hr := radial_decrease hz hD hd
  refine ⟨hu.trans hr.1,le_trans ?_ hr.2⟩
  exact mul_le_mul (by linarith) hu (bell_positive _).le (by linarith)

end Wits.Gaussian.V13.FixedPath
