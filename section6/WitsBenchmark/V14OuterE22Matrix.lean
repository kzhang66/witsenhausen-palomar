/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Floor_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Lift13
open Central Parameters Rows Rows.Thirteen Local13

def weight : Fin 11 → ℤ := ![16,12,8,6,5,4,4,4,5,6,8]
def rowCount (i : Cell) := ∑ j, Lift.matrix i j * weight j
def colCount (j : Fin 11) := ∑ i, (upper i:ℤ) * rowCount i * Lift.matrix i j
theorem check_weights : ∀ j, 0 < weight j ∧ ∀ i, 0 < Lift.matrix i j := by decide +kernel
theorem check_price : ∀ j, 100*colCount j ≤ 784*floorD j*(2:ℤ)^210*weight j := by decide +kernel

def entry (i : Cell) (j : Fin 11) : ℝ :=
  (rowCount i:ℝ)*(Lift.matrix i j:ℝ)/((2:ℝ)^210*(weight j:ℝ))

theorem pos_weight (j : Fin 11) : 0 < (weight j:ℝ) := by exact_mod_cast (check_weights j).1
theorem pos_matrix (i : Cell) (j : Fin 11) : 0 < (Lift.matrix i j:ℝ) := by
  exact_mod_cast (check_weights j).2 i
theorem row_sum (i : Cell) :
    (rowCount i:ℝ) = ∑ j, (Lift.matrix i j:ℝ) * (weight j:ℝ) := by
  unfold rowCount
  push_cast
  rfl

theorem pos_row (i : Cell) : 0 < (rowCount i:ℝ) := by
  rw [row_sum]
  exact Finset.sum_pos (fun j _ => mul_pos (pos_matrix i j) (pos_weight j)) Finset.univ_nonempty

theorem pos_entry (i : Cell) (j : Fin 11) : 0 < entry i j :=
  div_pos (mul_pos (pos_row i) (pos_matrix i j)) (mul_pos (by positivity) (pos_weight j))

theorem weighted_square (v : Fin 11 → ℝ) (i : Cell) :
    (Lift.shift v i)^2 ≤ ∑ j, entry i j * (v j)^2 := by
  have hc := Finset.sq_sum_div_le_sum_sq_div Finset.univ
    (fun j => (Lift.matrix i j:ℝ)*v j) (g:=fun j => (Lift.matrix i j:ℝ)*(weight j:ℝ))
    (fun j _ => mul_pos (pos_matrix i j) (pos_weight j))
  rw [←row_sum,div_le_iff₀ (pos_row i)] at hc
  rw [Lift.shift,←Finset.sum_div,div_pow,←pow_mul,show (105:ℕ)*2 = 210 from rfl]
  apply le_trans (div_le_div_of_nonneg_right hc (by positivity))
  rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  apply le_of_eq
  have hm := pos_matrix i j
  have hw := pos_weight j
  unfold entry
  field_simp

theorem column (j : Fin 11) : (∑ i, (upper i:ℝ) * entry i j) ≤ 2.8^2*(floorD j:ℝ) := by
  have hh : 100*(colCount j:ℝ) ≤ 784*(floorD j:ℝ)*(2:ℝ)^210*(weight j:ℝ) := by
    exact_mod_cast check_price j
  have hw := pos_weight j
  refine le_trans (b:=(colCount j:ℝ)/((2:ℝ)^210*(weight j:ℝ))) ?_ ?_
  · rw [colCount,Int.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    unfold entry
    push_cast
    exact le_of_eq (by ring)
  rw [div_le_iff₀ (by positivity)]
  linarith only [hh]
end Debit.Lift13

end Wits.Gaussian.V14.Outer
