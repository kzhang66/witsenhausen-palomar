/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYEntry
public import WitsBenchmark.V13EndPathYSeamMap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def colSquared (i : Fin 13) := ∑ k, unitLift i k ^ 2
def frobWeight (t : Fin 14 → ℝ) := ∑ i, cellMass t i*colSquared i

theorem q_row {m : ℝ} (hm : m ≤ massUnit*hiN i) :
    m*colSquared i ≤ (qRowN i:ℝ)/qScale := by
  rw [colSquared,qRowN,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => entry_cap i j hm

theorem frobenius_sq {t : Fin 14 → ℝ} (ht : nearCuts t) :
    frobWeight t < 6.24 := by
  refine lt_of_le_of_lt ?_ q_total
  rw [frobWeight,Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => q_row (true_bounds ht j).2

theorem lift_decompose (v : Fin 14 → ℝ) (i : Fin 13) :
    lifted v i = ∑ k, unitLift i k * scaledVel v k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [unitLift,scaledVel,←mul_assoc,div_mul_cancel₀ _ (lam_pos k).ne']
  rfl

theorem lift_cauchy (v : Fin 14 → ℝ) (i : Fin 13) :
    lifted v i^2 ≤ colSquared i * speedZero v^2 := by
  rw [lift_decompose,←speed_square]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem lift_squares {t : Fin 14 → ℝ} (ht : nearCuts t) (v : Fin 14 → ℝ) :
    (∑ i, cellMass t i * lifted v i ^ 2) ≤ 6.24*speedZero v^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (frobenius_sq ht).le (sq_nonneg _))
  rw [frobWeight,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp : 0 ≤ cellMass t i :=
    le_trans (mul_nonneg massUnit_pos.le (Nat.cast_nonneg _)) (true_bounds ht i).1
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (lift_cauchy v i) hp

end Wits.Gaussian.V13.FixedPath
