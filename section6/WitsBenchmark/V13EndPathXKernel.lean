/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXReproduce
public import WitsBenchmark.V13EndPathXEndpoint_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


def maxK : ℝ := 46^2/2*Real.exp (45*46*0.00061)

theorem pos_maxK : 0 < maxK := by unfold maxK;positivity

theorem sum_odd_half (n : ℕ) :
    ∑ k ∈ Finset.range n, (2*(k:ℝ)+1)/2 = (n:ℝ)^2/2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

theorem kernel_bound (hx : |x-1| ≤ 0.00061) : scalarW (kernel46 x) (kernel46 x) ≤ maxK := by
  rw [kernel_square]
  unfold maxK
  have he : (46:ℝ)^2/2 = ∑ k ∈ Finset.range 46, (2*(k:ℝ)+1)/2 := by
    rw [sum_odd_half];norm_num
  rw [he,Finset.sum_mul]
  unfold kernel46 seriesW
  refine Finset.sum_le_sum fun j hj => ?_
  rw [mul_assoc,←sq]
  exact mul_le_mul_of_nonneg_left (leg_square_upper (Finset.mem_range.mp hj) hx) (by positivity)

end Wits.Gaussian.V13.FixedPath
