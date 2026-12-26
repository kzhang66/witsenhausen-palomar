/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYQNorm

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def quad11 (A : Fin 11 → Fin 11 → ℝ) (u : Fin 11 → ℝ) :=
  ∑ i, ∑ j, A i j * (u i * u j)
def matvec11 (A : Fin 11 → Fin 11 → ℝ) (b : Fin 11 → ℝ) (i : Fin 11) :=
  ∑ j, A i j * b j

theorem two_entry {u v b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    2*(u*v) ≤ c*(u^2/b) + b*(v^2/c) := by
  field_simp
  nlinarith only [sq_nonneg (c*u-b*v)]

theorem row_square (A : Fin 11 → Fin 11 → ℝ) (b u : Fin 11 → ℝ) (r : ℝ)
    (hb : ∀ i, 0 < b i) (hr : ∀ i, matvec11 A b i ≤ r*b i) :
    (∑ i, ∑ j, A i j*b j*(u i^2/b i)) ≤ r*∑ i, u i^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (hr i) (div_nonneg (sq_nonneg _) (hb i).le)).trans_eq ?_
  rw [mul_assoc,mul_div_cancel₀ _ (hb i).ne']

end Wits.Gaussian.V13.FixedPath
