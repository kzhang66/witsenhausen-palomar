/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathYVerify

@[expose] public section

/-! ### V13EndPathYNodeCap_T -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def barMass (i : Fin 13) (j : Fin 48) :=
  (((upperMass i).getD j.val 0:ℕ):ℝ)/massUnit160




end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathYRows -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem cast_right (C : IMat) (d : Fin 11 → ℤ) (k : Fin 11) :
    matvec11 (valueMat C) (fun j => (d j:ℝ)) k = (rightCheck C d k:ℝ)/matrixUnit := by
  rw [matvec11,rightCheck,Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [valueMat,div_mul_eq_mul_div,Int.cast_mul]

theorem positive_D (k : Fin 11) : 0 < (rightD k:ℝ) := by exact_mod_cast (rows_checked k).1
theorem positive_W (k : Fin 11) : 0 < (rightW k:ℝ) := by exact_mod_cast (rows_checked k).2.1

theorem upper_row (k : Fin 11) :
    matvec11 (valueMat boundN) (fun j => (rightD j:ℝ)) k < 0.000428919*(rightD k:ℝ) := by
  have hh : 10^9*(rightCheck boundN rightD k:ℝ) <
      428919*(matrixUnit:ℝ)*rightD k := by exact_mod_cast (rows_checked k).2.2.1
  rw [cast_right,div_lt_iff₀ matrix_unit_pos]
  linarith only [hh]

theorem lower_row (k : Fin 11) :
    0.0535761*(rightW k:ℝ) < matvec11 (valueMat boundZ) (fun j => (rightW j:ℝ)) k := by
  have hh : 535761*(matrixUnit:ℝ)*rightW k <
      10^7*(rightCheck boundZ rightW k:ℝ) := by exact_mod_cast (rows_checked k).2.2.2
  rw [cast_right,lt_div_iff₀ matrix_unit_pos]
  linarith only [hh]

theorem printed_rows (k : Fin 11) :
    matvec11 (valueMat boundN) (fun j => (rightD j:ℝ)) k / (rightD k:ℝ) < 0.00042892 ∧
    0.053576 < matvec11 (valueMat boundZ) (fun j => (rightW j:ℝ)) k / (rightW k:ℝ) := by
  rw [div_lt_iff₀ (positive_D _),lt_div_iff₀ (positive_W _)]
  constructor <;> linarith only [upper_row k,lower_row k,positive_D k,positive_W k]

end Wits.Gaussian.V13.FixedPath
end
end
