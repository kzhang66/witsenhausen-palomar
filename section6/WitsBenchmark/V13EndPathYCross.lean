/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYDiagonal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def crossAdmits (C : RM) :=
  ∀ i j, valueMat (get11 crossLo) i j ≤ C i j ∧ C i j ≤ valueMat (get11 crossHi) i j
def symCross (C : RM) (i j : Fin 11) := (C i j + C j i)/2

theorem cross_possible : crossAdmits (valueMat (get11 crossLo)) := by
  intro i j
  exact ⟨le_rfl,div_le_div_of_nonneg_right
    (Int.cast_le.mpr (comparisons_checked i j).2.2) matrix_unit_pos.le⟩

theorem cross_symmetric {C : RM} (h : crossAdmits C) (i j : Fin 11) :
    valueMat boundZ i j ≤ symCross C i j ∧
    (i ≠ j → symCross C i j ≤ -valueMat boundZ i j) := by
  have hp := matrix_unit_pos
  have hl : 2*(boundZ i j:ℝ) ≤ (get11 crossLo i j:ℝ)+get11 crossLo j i := by
    exact_mod_cast (comparisons_checked i j).1
  obtain ⟨hi,hi'⟩ := h i j
  obtain ⟨hj,hj'⟩ := h j i
  unfold valueMat symCross at *
  constructor
  · have he := div_le_div_of_nonneg_right hl hp.le
    rw [add_div,mul_div_assoc] at he
    linarith only [he,hi,hj]
  · intro hne
    have hu : (get11 crossHi i j:ℝ)+get11 crossHi j i ≤ -(2*(boundZ i j:ℝ)) := by
      exact_mod_cast (comparisons_checked i j).2.1 hne
    have he := div_le_div_of_nonneg_right hu hp.le
    rw [add_div,neg_div,mul_div_assoc] at he
    linarith only [he,hi',hj']

theorem cross_entry {C : RM} (h : crossAdmits C) (u : Fin 11 → ℝ) (i j : Fin 11) :
    valueMat boundZ i j * (|u i| * |u j|) ≤ symCross C i j*(u i*u j) := by
  obtain ⟨hl,hu⟩ := cross_symmetric h i j
  rw [←abs_mul]
  by_cases he : 0 ≤ u i*u j
  · rw [abs_of_nonneg he];exact mul_le_mul_of_nonneg_right hl he
  · have hn : i ≠ j := fun hij => he (by rw [hij];exact mul_self_nonneg _)
    rw [abs_of_neg (lt_of_not_ge he),mul_neg,←neg_mul]
    exact mul_le_mul_of_nonpos_right (hu hn) (le_of_not_ge he)

theorem symmetric_quad (C : RM) (u : Fin 11 → ℝ) : quad11 (symCross C) u = quad11 C u := by
  have he : (∑ i, ∑ j, C j i*(u i*u j)) = quad11 C u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (u j)]
  have hh : 2*quad11 (symCross C) u = quad11 C u + ∑ i, ∑ j, C j i*(u i*u j) := by
    rw [quad11,quad11,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold symCross
    ring
  linarith only [he,hh]

theorem finite_cross {C : RM} (h : crossAdmits C) (u : Fin 11 → ℝ) :
    0.0535761*(∑ i, u i^2) ≤ quad11 C u := by
  have hh := (finite_disk_bounds (fun j => |u j|)).2
  simp only [sq_abs] at hh
  rw [←symmetric_quad]
  exact hh.trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => cross_entry h u i j)

end Wits.Gaussian.V13.FixedPath
