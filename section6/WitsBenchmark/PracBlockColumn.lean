/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockSweep

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

variable {h : Head} {l r : ℕ}

def atCol (h : Head) (j : ℕ) :=
  if j < h.1 then low (walk h.2.2.1 (h.1-1-j))
  else low (walk h.2.2.2 (j-h.1))

def intervalCode (h : Head) (t n : ℕ) :=
  ∑ j ∈ Finset.range n, atCol h (t+j)*radix^j

theorem col_small (h : Head) (j : ℕ) : atCol h j < unitB := by
  unfold atCol
  split <;> exact low_bound _

theorem full_west (hk : t+b ≤ h.1) :
    intervalCode h t b = loadB (walk h.2.2.1 (h.1-(t+b))) b := by
  unfold intervalCode loadB
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [atCol,if_pos (by omega),← walk_add,show h.1-(t+b)+(b-1-j)=h.1-1-(t+j) by omega]

theorem full_east (hk : h.1 ≤ t) (b : ℕ) :
    intervalCode h t b = loadF (walk h.2.2.2 (t-h.1)) (b-b) b := by
  unfold intervalCode loadF
  apply Finset.sum_congr rfl
  intro j _
  rw [atCol,if_neg (by omega),← walk_add,show t-h.1+j=t+j-h.1 by omega,Nat.sub_self,zero_add]

theorem two_sides (hk : t < h.1) (hu : h.1 < t+b) :
    intervalCode h t b = loadB h.2.2.1 (h.1-t) + loadF h.2.2.2 (b-(t+b-h.1)) (t+b-h.1) := by
  have he : intervalCode h t b =
      ∑ j ∈ Finset.range ((h.1-t)+(t+b-h.1)), atCol h (t+j)*radix^j := by
    rw [show (h.1-t)+(t+b-h.1)=b by omega];rfl
  rw [he,Finset.sum_range_add]
  congr 1
  · unfold loadB
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [atCol,if_pos (by omega),show h.1-t-1-j=h.1-1-(t+j) by omega]
  unfold loadF
  apply Finset.sum_congr rfl
  intro j _
  rw [atCol,if_neg (by omega),show t+(h.1-t+j)-h.1=j by omega,show b-(t+b-h.1)=h.1-t by omega]

def East (h : Head) (t q : ℕ) := h.1 < t → q = walk h.2.2.2 (t-h.1)
def West (h : Head) (t q : ℕ) := t < h.1 → q = walk h.2.2.1 (h.1-t)

theorem in_west (hk : t ≤ h.1) (hr : West h t r) :
    (if h.1=t then h.2.2.1 else r) = walk h.2.2.1 (h.1-t) := by
  split
  next e => rw [e,Nat.sub_self,walk]
  next e => exact hr (by omega)

theorem in_east (hk : h.1 ≤ t) (hl : East h t l) :
    (if h.1=t then h.2.2.2 else l) = walk h.2.2.2 (t-h.1) := by
  split
  next e => rw [e,Nat.sub_self,walk]
  next e => exact hl (by omega)

end Wits.Gaussian.Reference.Rule.Block
