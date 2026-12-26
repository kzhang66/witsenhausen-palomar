/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockState

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

def walk (i : ℕ) : ℕ → ℕ
  | 0 => i
  | n+1 => nextB (walk i n)

theorem walk_safe (h : i < pairB) (n : ℕ) : walk i n < pairB := by
  induction n with
  | zero => exact h
  | succ n ih => exact next_safe ih

theorem walk_add (i n m : ℕ) : walk i (n+m) = walk (walk i n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc,walk,walk,ih]

theorem walk_none (n : ℕ) : walk 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,next_none]

theorem low_none : low 0 = 0 := by simp [low]

theorem edge_restore (hw : w < unitB) (r : ℕ) :
    nextB (edge w r) = edge ((w*r) >>> 226) ((r*decay) >>> 226) := by
  by_cases h : w=0
  · rw [h,edge_none,next_none,zero_mul,Nat.zero_shiftRight,edge_none]
  rw [nextB,edge_low hw,edge_high hw h]

def loadF (i a n : ℕ) := ∑ j ∈ Finset.range n, low (walk i j) * radix^(a+j)
def loadB (i n : ℕ) := ∑ j ∈ Finset.range n, low (walk i (n-1-j)) * radix^j

theorem loadF_add (i a n : ℕ) :
    loadF i a (n+1) = loadF (nextB i) (a+1) n + low i*radix^a := by
  unfold loadF
  rw [Finset.sum_range_succ']
  simp only [walk,add_zero]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [show nextB i=walk i 1 from rfl,← walk_add,
    Nat.add_comm 1 j,walk,show a+(j+1)=a+1+j by omega]

theorem loadB_add (i n : ℕ) :
    loadB i (n+1) = loadB (nextB i) n + low i*radix^n := by
  unfold loadB
  rw [Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel,Nat.sub_self,walk]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [show nextB i=walk i 1 from rfl,← walk_add,show 1+(n-1-j)=n-j by omega]

end Wits.Gaussian.Reference.Rule.Block
