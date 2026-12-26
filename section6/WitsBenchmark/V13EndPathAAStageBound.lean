/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAHorner

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem phase_argument (hx : x ∈ Icc (-100:ℝ) 0) :
    val430 (sf430 (x/1024)) ∈ Icc (-0.098:ℝ) 0 ∧ x/1024 ∈ Icc (-0.098:ℝ) 0 := by
  obtain ⟨hl,hu⟩ := phase_round (x/1024)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hl,hu,eps430_tiny,hx.1,hx.2]

theorem stage_interval (ha : a ∈ Icc (-0.098:ℝ) 0) (hu : u ∈ Icc (0:ℝ) 1) (hr : 1 ≤ r) :
    a*u/r ∈ Icc (-0.098:ℝ) 0 := by
  have hp : 0 < r := by linarith
  refine ⟨(le_div_iff₀ hp).mpr ?_,div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg ha.2 hu.1) hp.le⟩
  exact (mul_le_mul_of_nonpos_left hr (by norm_num : (-0.098:ℝ) ≤ 0)).trans
    ((mul_le_mul_of_nonpos_left hu.2 (by norm_num : (-0.098:ℝ) ≤ 0)).trans
      (mul_le_mul_of_nonneg_right ha.1 hu.1))

theorem stage_gap (ha : a ∈ Icc (-0.098:ℝ) 0) (hy : y ∈ Icc (0:ℝ) 1)
    (hax : |a-x| ≤ eps430) (huy : |u-y| ≤ 3*eps430) (hr : 1 ≤ r) :
    |val430 (sf430 (a*u/r))-y*x/r| ≤ 3*eps430 := by
  refine (abs_sub_le _ (a*u/r) _).trans ((add_le_add (phase_width _) le_rfl).trans ?_)
  rw [←sub_div,abs_div,abs_of_pos (by linarith : 0 < r)]
  have h1 : |a| ≤ 0.098 := abs_le.mpr ⟨ha.1,ha.2.trans (by norm_num)⟩
  have h2 : |y| ≤ 1 := by rw [abs_of_nonneg hy.1];exact hy.2
  have h3 : |a*u-y*x| ≤ 0.098*(3*eps430)+eps430 := by
    rw [mul_comm y x]
    refine (abs_sub_le _ (a*y) _).trans ?_
    rw [←mul_sub,←sub_mul,abs_mul,abs_mul]
    exact add_le_add (mul_le_mul h1 huy (abs_nonneg _) (by norm_num))
      ((mul_le_of_le_one_right (abs_nonneg _) h2).trans hax)
  have hh := (div_le_self (abs_nonneg (a*u-y*x)) hr).trans h3
  linarith only [hh,eps430_pos]

end Wits.Gaussian.V13.FixedPath
