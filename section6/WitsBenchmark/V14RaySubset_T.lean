/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14RayRectTests

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

theorem one_low (i : Bool) (h : lowTest i n = true) :
    request (L i) (44490+n) (peak (L i) (44490+n) 40) + 0.000031 ≤ lowBill i n := by
  unfold lowTest at h
  have he := real_charge h (by norm_num [lowDen])
  refine le_trans ?_ (cost_low i n)
  unfold lowDen at he
  push_cast at he
  linarith only [he]

theorem one_high (i : Bool) (h : highTest i m n = true) :
    request (H i m) (49500+n) (peak (H i m) (49500+n) 200) + 0.000062 ≤ highBill i m n := by
  unfold highTest at h
  have he := real_charge h (by norm_num [highDen])
  refine le_trans ?_ (cost_high i m n)
  unfold highDen at he
  push_cast at he
  linarith only [he]

def Interior := ∀ i,
  (∀ n, 81 ≤ n → n < 630 → ¬(i = false ∧ n = 376) → ¬(i = true ∧ n = 384) →
    lowTest i n = true) ∧
  (∀ m ≤ 9, ∀ n, 4200 < n → n < 5640 → ¬(i = false ∧ m = 0 ∧ n = 5398) →
    ¬(i = true ∧ m = 1 ∧ n = 4760) → highTest i m n = true)





theorem remaining_count :
    (630-81)*2-2 + ((5640-4201)*20-2) = (29874:ℕ) ∧
    ((630-81)*2-2)*7500 + ((5640-4201)*20-2)*600 = (25486800:ℕ) := by decide +kernel

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
