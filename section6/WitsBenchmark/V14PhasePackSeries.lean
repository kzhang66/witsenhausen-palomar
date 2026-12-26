/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP85TallyTrialBins_M
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def R7 : ℕ := 2^slot
def pos7 (r : Bool) (n j : ℕ) := if r then j else n - 1 - j

def word7 (r : Bool) (n : ℕ) (A : ℕ → ℕ) (i : ℕ) :=
  ∑ j ∈ Finset.range n, A (i+j) * R7 ^ pos7 r n j

theorem append_formula (r : Bool) (n m a b : ℕ) :
    appendWord r n m a b =
      if r then a + b * R7^n else a * R7^m + b := by
  cases r <;> simp only [appendWord,R7,if_true,if_false,Bool.false_eq_true,← pow_mul]
  · exact congrArg (· + b) (Nat.shiftLeft_eq a (slot*m))
  · exact congrArg (a + ·) (Nat.shiftLeft_eq b (slot*n))

theorem word_append (r : Bool) (n m : ℕ) (A : ℕ → ℕ) (i : ℕ) :
    word7 r (n+m) A i = appendWord r n m (word7 r n A i) (word7 r m A (i+n)) := by
  rw [append_formula]
  cases r
  · simp only [if_false,Bool.false_eq_true,word7,pos7,Finset.sum_range_add,Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [mul_assoc,← pow_add,show n+m-1-j=n-1-j+m by omega]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Nat.add_assoc,show n+m-1-(n+j)=m-1-j by omega]
  · simp only [if_true,word7,pos7,Finset.sum_range_add,Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Nat.add_assoc,mul_assoc,← pow_add,show n+j=j+n by omega]

theorem word_single (r : Bool) (A : ℕ → ℕ) (i : ℕ) :
    word7 r 1 A i = A i := by
  cases r <;> simp [word7,pos7]

variable {r : Bool} {c : ℕ} {A B : ℕ → ℕ}

def Steps (c : ℕ) (A B : ℕ → ℕ) :=
  ∀ i, nextNat (A i) (B i) = A (i+1) ∧ nextNat (B i) c = B (i+1)

def EngineSpec (r : Bool) (c : ℕ) (A B : ℕ → ℕ) (n : ℕ) (F : Engine) :=
  ∀ i, F r c (A i) (B i) = (A (i+n), B (i+n), word7 r n A i)

theorem leaf_spec (hh : Steps c A B) (r : Bool) (n : ℕ) :
    EngineSpec r c A B n (leaf n) := by
  induction n with
  | zero =>
    intro i
    simp [leaf,word7]
  | succ n ih =>
    intro i
    rw [leaf,(hh i).1,(hh i).2,ih]
    have hw := word_append r 1 n A i
    rw [word_single,show 1+n=n+1 by omega] at hw
    rw [hw,show i+(n+1)=i+1+n by omega]

theorem join_spec {n m : ℕ} {F G : Engine}
    (h : EngineSpec r c A B n F) (k : EngineSpec r c A B m G) :
    EngineSpec r c A B (n+m) (composeBlock n m F G) := by
  intro i
  simp only [composeBlock,h i,k (i+n),word_append,Nat.add_assoc]

theorem block_spec (hh : Steps c A B) (r : Bool) (n : ℕ) :
    EngineSpec r c A B (blockWidth n) (blockTree n) := by
  induction n with
  | zero => exact leaf_spec hh r 27
  | succ n ih =>
    rw [blockTree,show blockWidth (n+1) = blockWidth n + blockWidth n by
      rw [blockWidth,blockWidth,pow_succ];ring]
    exact join_spec ih ih

theorem run3105_spec (hh : Steps c A B) (r : Bool) :
    EngineSpec r c A B 3105 run3105 :=
  join_spec (block_spec hh r 6) (join_spec (block_spec hh r 5)
    (join_spec (block_spec hh r 4) (join_spec (block_spec hh r 1) (block_spec hh r 0))))

end Wits.Gaussian.V14.Phase
