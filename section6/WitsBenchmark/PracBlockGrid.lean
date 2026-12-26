/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockReceipt
public import WitsBenchmark.PracRuleTotals_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

theorem sum_grid (g : ℤ → ℤ) :
    (∑ j ∈ Finset.range 174721, g ((j:ℤ)-87360)) = ∑ j ∈ grid86, g j := by
  refine Finset.sum_bij (s:=Finset.range 174721) (t:=grid86) (f:=fun j => g ((j:ℤ)-87360)) (g:=g)
    (fun j _ => (j:ℤ)-87360) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [grid86,Finset.mem_Icc]
    omega
  · intro i _ j _ he
    omega
  · intro j hj
    rw [grid86,Finset.mem_Icc] at hj
    exact ⟨(j+87360).toNat,Finset.mem_range.mpr (by omega),by omega⟩
  · intro _ _;rfl

theorem sum_physical {v : ℕ → ℕ} {g : ℤ → ℤ}
    (he : ∀ j : ℕ, (v j:ℤ) = g ((j:ℤ)-87360)) (hz : g 87360 = 0) :
    (portion v 0 174720:ℤ) = ∑ j ∈ grid86, g j := by
  rw [← sum_grid,show 174721=174720+1 by rfl,Finset.sum_range_succ]
  rw [show ((174720:ℕ):ℤ)-87360=87360 by norm_num,hz,add_zero]
  simp only [portion,Nat.zero_add,Nat.cast_sum,he]

end Wits.Gaussian.Reference.Rule.Block
