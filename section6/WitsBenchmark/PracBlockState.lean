/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockCore_M
public import WitsBenchmark.PracRuleData_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

def unitB : ℕ := 2^226
def pairB : ℕ := 2^452
def radix : ℕ := 2^1440
def low (i : ℕ) := i % unitB
def high (i : ℕ) := i / unitB
def nextB (i : ℕ) := edge ((low i * high i) >>> 226) ((high i * decay) >>> 226)

theorem pos_unitB : 0 < unitB := by decide +kernel
theorem pos_radix : 0 < radix := by decide +kernel
theorem pos_pairB : 0 < pairB := by decide +kernel
theorem square_pair : unitB*unitB = pairB := by decide +kernel
theorem drop_less : decay < unitB := by decide +kernel

theorem low_bound (i : ℕ) : low i < unitB := Nat.mod_lt i pos_unitB
theorem high_bound (h : i < pairB) : high i < unitB :=
  (Nat.div_lt_iff_lt_mul pos_unitB).mpr (by rw [square_pair];exact h)

theorem edge_sum (hw : w ≠ 0) (r : ℕ) :
    edge w r = w + unitB*r := by
  rw [edge,if_neg hw,Nat.shiftLeft_eq,mul_comm r]
  rfl

theorem edge_bound (hw : w < unitB) (hr : r < unitB) :
    edge w r < pairB := by
  by_cases h : w = 0
  · rw [edge,if_pos h];exact pos_pairB
  rw [edge_sum h,← square_pair]
  calc
    _ < unitB + unitB*r := Nat.add_lt_add_right hw _
    _ = unitB*(r+1) := by ring
    _ ≤ unitB*unitB := Nat.mul_le_mul_left _ hr

theorem edge_low (hw : w < unitB) (r : ℕ) : low (edge w r) = w := by
  by_cases h : w = 0
  · simp [low,edge,h]
  rw [low,edge_sum h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw]

theorem edge_high (hw : w < unitB) (h : w ≠ 0) (r : ℕ) : high (edge w r) = r := by
  rw [high,edge_sum h,Nat.add_mul_div_left _ _ pos_unitB,Nat.div_eq_of_lt hw,zero_add]

theorem small_product (hw : w < unitB) (hr : r < unitB) : (w*r) >>> 226 < unitB := by
  rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.div_lt_iff_lt_mul pos_unitB).mpr
    ((Nat.mul_le_mul_left _ hr.le).trans_lt (Nat.mul_lt_mul_of_pos_right hw pos_unitB))

theorem next_safe (h : i < pairB) : nextB i < pairB :=
  edge_bound (small_product (low_bound _) (high_bound h)) (small_product (high_bound h) drop_less)

theorem edge_none (r : ℕ) : edge 0 r = 0 := by simp [edge]
theorem next_none : nextB 0 = 0 := by simp [nextB,low,edge_none]

end Wits.Gaussian.Reference.Rule.Block
