/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXEndpoint_M
public import WitsBenchmark.V13EndPathXMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


theorem base_nonzero : (legBase:ℝ) ≠ 0 := by
  exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos 91)

theorem leg_mono_orthogonal (hk : k < 46) (hm : m < k) :
    scalarW (legP k) (shifted m) = 0 := by
  have he := scaled_moment hk (hm.trans hk)
  have ha : momentZ k m = 0 := (orthogonal_data ⟨k,hk⟩).2 ⟨m,hm⟩
  rw [ha,Int.cast_zero,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left base_nonzero

theorem off_diag (hk : k < 46) (hm : m < k) : scalarW (legP k) (legP m) = 0 := by
  rw [legendre_scalar (p_cont _)]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [leg_mono_orthogonal hk (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hm),mul_zero]

theorem leg_orthogonal (hk : k < 46) (hm : m < 46) (hne : k ≠ m) :
    scalarW (legP k) (legP m) = 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [scalar_swap];exact off_diag hm h
  · exact off_diag hk h

theorem leg_area (hk : k < 46) : (2*(k:ℝ)+1)*scalarW (legP k) (legP k) = 2 := by
  rw [legendre_scalar (p_cont _),Finset.sum_range_succ,
    Finset.sum_eq_zero (fun j hj => show (legZ k j:ℝ)*scalarW (legP k) (shifted j) = 0 by
      rw [leg_mono_orthogonal hk (Finset.mem_range.mp hj),mul_zero]),zero_add]
  have hh : (2*(k:ℝ)+1)*(legZ k k:ℝ)*(momentZ k k:ℝ) = (legBase:ℝ) := by
    exact_mod_cast (orthogonal_data ⟨k,hk⟩).1
  have he : (legBase:ℝ)*scalarW (legP k) (shifted k) = 2*(momentZ k k:ℝ) :=
    scaled_moment hk hk
  apply mul_left_cancel₀ base_nonzero
  linear_combination ((2*(k:ℝ)+1)*(legZ k k:ℝ))*he + 2*hh

end Wits.Gaussian.V13.FixedPath
