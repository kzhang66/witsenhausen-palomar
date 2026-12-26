/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXOrthogonal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


def kernel46 (x : ℝ) :=
  seriesW legP (fun k => (2*(k:ℝ)+1)/2*legP k x) 46

theorem kernel_cont (x : ℝ) : Continuous (kernel46 x) := by
  unfold kernel46 seriesW
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul (p_cont k))

theorem reproduce_leg (hk : k < 46) (x : ℝ) :
    scalarW (kernel46 x) (legP k) = legP k x := by
  rw [scalar_swap,kernel46,series_scalar p_cont (p_cont _),Finset.sum_eq_single_of_mem k
    (Finset.mem_range.mpr hk)]
  · linear_combination (legP k x/2)*leg_area hk
  · intro m hm hne
    rw [leg_orthogonal hk (Finset.mem_range.mp hm) hne.symm,mul_zero]

theorem reproduce_shifted (hk : k < 46) (x : ℝ) :
    scalarW (kernel46 x) (shifted k) = shifted k x := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have he := reproduce_leg hk x
    rw [legendre_scalar (kernel_cont _),legP,Finset.sum_range_succ,Finset.sum_range_succ] at he
    have hh : (∑ j ∈ Finset.range k, (legZ k j:ℝ)*scalarW (kernel46 x) (shifted j)) =
        ∑ j ∈ Finset.range k, (legZ k j:ℝ)*coordT x^j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have ha := Finset.mem_range.mp hj
      rw [ih j ha (ha.trans hk)];rfl
    rw [hh] at he
    exact mul_left_cancel₀ (leg_leading hk) (add_left_cancel he)

theorem kernel_square (x : ℝ) : scalarW (kernel46 x) (kernel46 x) = kernel46 x x := by
  have he := series_scalar p_cont (kernel_cont x) (fun k => (2*(k:ℝ)+1)/2*legP k x) 46
  refine he.trans ?_
  unfold kernel46 seriesW
  refine Finset.sum_congr rfl fun k hk => ?_
  exact congrArg (fun q => (2*(k:ℝ)+1)/2*legP k x*q) (reproduce_leg (Finset.mem_range.mp hk) x)

end Wits.Gaussian.V13.FixedPath
