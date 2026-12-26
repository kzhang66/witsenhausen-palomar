/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYNodeCap_T_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem n_nonneg (k l : Fin 11) : 0 ≤ valueMat boundN k l :=
  div_nonneg (Int.cast_nonneg (signs_checked k l).1) matrix_unit_pos.le

theorem n_symmetric (k l : Fin 11) : valueMat boundN k l = valueMat boundN l k := by
  rw [valueMat,valueMat,boundN,boundN,max_comm]

theorem z_nonpos (k l : Fin 11) (hne : k ≠ l) : valueMat boundZ k l ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr ((signs_checked k l).2.2 hne)) matrix_unit_pos.le

theorem z_symmetric (k l : Fin 11) : valueMat boundZ k l = valueMat boundZ l k := by
  rw [valueMat,valueMat,(signs_checked k l).2.1]

theorem finite_disk_bounds (u : Fin 11 → ℝ) :
    quad11 (valueMat boundN) u ≤ 0.000428919*∑ i, u i^2 ∧
    0.0535761*(∑ i, u i^2) ≤ quad11 (valueMat boundZ) u :=
  ⟨upward_disk n_symmetric (fun i j _ => n_nonneg i j) positive_D
    (fun k => (upper_row k).le) u,
   downward_disk z_symmetric z_nonpos positive_W (fun k => (lower_row k).le) u⟩

theorem raw_upper (k l : Fin 11) :
    valueMat (get11 outerN) k l ≤ valueMat boundN k l :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) matrix_unit_pos.le

theorem finite_gram (u : Fin 11 → ℝ) :
    quad11 (valueMat (get11 outerN)) (fun k => |u k|) ≤ 0.000428919*∑ k, u k^2 := by
  have h := (finite_disk_bounds (fun k => |u k|)).1
  simp only [sq_abs] at h
  refine le_trans ?_ h
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (raw_upper _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end Wits.Gaussian.V13.FixedPath
