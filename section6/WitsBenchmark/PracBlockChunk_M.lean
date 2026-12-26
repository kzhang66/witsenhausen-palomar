/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracBlockWalk

@[expose] public section

/-! ### PracBlockChunk -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

theorem shift_pair (z : ℕ) : z <<< 452 = pairB*z := by
  rw [Nat.shiftLeft_eq,mul_comm];rfl

theorem shift_cell (z n : ℕ) : z <<< (1440*n) = z*radix^n := by
  rw [Nat.shiftLeft_eq,pow_mul];rfl

theorem finish_at (i n : ℕ) : walk i (n+1) = walk (nextB i) n := by
  rw [show nextB i = walk i 1 from rfl,← walk_add,Nat.add_comm 1 n]

theorem chunk_zero (dir : Bool) (b w r acc : Nat) : chunk dir b 0 w r acc = edge w r + (acc <<< 452) := by
  delta chunk;rfl
theorem chunk_succ (dir : Bool) (b n w r acc : Nat) : chunk dir b (n+1) w r acc =
    chunk dir b n ((w*r) >>> 226) ((r*decay) >>> 226)
      (if dir then acc+(w <<< (1440*(b-(n+1)))) else (acc <<< 1440)+w) := by
  delta chunk;rfl

theorem chunk_forward (hw : w < unitB) (hr : r < unitB) (hb : n ≤ b) (a : ℕ) :
    chunk true b n w r a =
      walk (edge w r) n + pairB * (a + loadF (edge w r) (b-n) n) := by
  induction n generalizing w r a with
  | zero => simp [chunk_zero,walk,shift_pair,loadF]
  | succ n ih =>
    rw [chunk_succ,if_pos rfl,ih (small_product hw hr) (small_product hr drop_less) (by omega),
      finish_at,loadF_add,edge_low hw,edge_restore hw,shift_cell,
      show b-(n+1)+1=b-n by omega]
    ring

theorem chunk_backward (hw : w < unitB) (hr : r < unitB) (b n a : ℕ) :
    chunk false b n w r a =
      walk (edge w r) n + pairB * (a*radix^n + loadB (edge w r) n) := by
  induction n generalizing w r a with
  | zero => simp [chunk_zero,walk,shift_pair,loadB]
  | succ n ih =>
    rw [chunk_succ,if_neg (by decide),ih (small_product hw hr) (small_product hr drop_less),
      finish_at,loadB_add,edge_low hw,edge_restore hw,Nat.shiftLeft_eq,pow_succ]
    change _ + pairB*((a*radix+w)*radix^n+_) = _
    ring

end Wits.Gaussian.Reference.Rule.Block
end
end

/-! ### PracBlockClean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

def Clean (x : ℕ) := x < pairB ∧ (low x = 0 → x = 0)
def Good (p : Head) := p.2.1 < 2^234 ∧ Clean p.2.2.1 ∧ Clean p.2.2.2

theorem edge_clean (hw : w < unitB) (hr : r < unitB) : Clean (edge w r) := by
  refine ⟨edge_bound hw hr,?_⟩
  rw [edge_low hw]
  exact fun e => by rw [e,edge_none]

theorem walk_clean (h : Clean i) (n : ℕ) : Clean (walk i n) := by
  cases n with
  | zero => exact h
  | succ n =>
    rw [walk,nextB]
    have hh := high_bound (walk_safe h.1 n)
    exact edge_clean (small_product (low_bound _) hh) (small_product hh drop_less)

theorem unpack_edge (h : Clean i) : edge (low i) (high i) = i := by
  by_cases hh : low i = 0
  · rw [hh,edge_none,h.2 hh]
  rw [edge_sum hh]
  exact Nat.mod_add_div _ _

theorem split_low (h : i < pairB) (x : ℕ) : (i+pairB*x) % 2^452 = i := by
  change (i+pairB*x) % pairB = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem split_high (h : i < pairB) (x : ℕ) : (i+pairB*x) >>> 452 = x := by
  rw [Nat.shiftRight_eq_div_pow]
  change (i+pairB*x) / pairB = _
  rw [Nat.add_mul_div_left _ _ pos_pairB,Nat.div_eq_of_lt h,zero_add]

theorem loadF_zero (a n : ℕ) : loadF 0 a n = 0 := by simp [loadF,walk_none,low_none]
theorem loadB_zero (n : ℕ) : loadB 0 n = 0 := by simp [loadB,walk_none,low_none]

end Wits.Gaussian.Reference.Rule.Block
end
end
