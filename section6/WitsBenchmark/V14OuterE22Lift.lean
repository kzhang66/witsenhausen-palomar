/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Matrix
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
variable {p : Parameters} {θ : ℝ} {c : Cut → ℝ}

theorem price_column (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Cuts c)
    (j : Fin 11) :
    (∑ i, weights (laws p c) i * entry i j) ≤ 2.8^2*dens p (refcut θ (free j)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (priced hp hθ j) (by norm_num))
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (column j) (massUnit_pos p).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (weights_bounds hp hc i).2 (pos_entry i j).le

theorem full_bound (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Cuts c) (v : Fin 11 → ℝ) :
    (∑ i, weights (laws p c) i * (Lift.shift v i)^2) ≤
      2.8^2*∑ j, dens p (refcut θ (free j)) * (v j)^2 := by
  refine le_trans (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (weighted_square v i) (show 0 ≤ weights (laws p c) i from
      measureReal_nonneg))) ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  simp only [←mul_assoc,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (price_column hp hθ hc j) (sq_nonneg _)

theorem squared (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :
    (V p θ c)^2 = ∑ j, dens p (refcut θ (free j)) * (diffcut c θ j)^2 := by
  have ht (q : Bool) : 0 ≤ (∑ i : Fin 11, if extreme i = q then
      dens p (refcut θ (free i)) * (diffcut c θ i)^2 else 0) := by
    apply Finset.sum_nonneg
    intro i _
    split
    · exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
    exact le_rfl
  rw [V,Real.sq_sqrt (by positivity),part,part,Real.sq_sqrt (ht false),
    Real.sq_sqrt (ht true),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hh : extreme j <;> simp

theorem exact_lift (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Cuts c) :
    (∑ i, weights (laws p c) i * (shift c (refcut θ) i)^2) ≤ (2.8*V p θ c)^2 := by
  rw [mul_pow,squared]
  exact full_bound hp hθ hc (diffcut c θ)
end Debit.Lift13

end Wits.Gaussian.V14.Outer
