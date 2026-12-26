/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayChecked

@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Finset
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def spot (k r : ℕ) := 100+k*25+r

def alpha (k r : ℕ) :=
  let n := spot k r
  saved n * (wL n*(25-r) + wR n*(25-(r+1)))

def beta (k r : ℕ) :=
  let n := spot k r
  saved n * (wL n*r + wR n*(r+1))

theorem split_rows (f : ℕ → ℕ) (m : ℕ) :
    (∑ n ∈ range (m*25), f (100+n)) =
    ∑ k ∈ range m, ∑ r ∈ range 25, f (spot k r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    conv_rhs => rw [sum_range_succ]
    simp only [spot,add_assoc]

theorem factor (q : Row) {k r : ℕ} (hk : k < 196) (hr : r < 25) :
    pair q q (spot k r) = alpha k r * q (k+4) + beta k r * q (k+5) := by
  have h₁ : spot k r / 25 = k+4 := by unfold spot; omega
  have h₂ : spot k r % 25 = r := by unfold spot; omega
  have h₃ : spot k r < 5000 := by unfold spot; omega
  simp only [pair,val,alpha,beta,saved_eq h₃,h₁,h₂,min_self,add_zero]
  ring

theorem suffix_eq {a b : Row}
    (h : ∀ k < 196, a k = fold (alpha k) 25 ∧ b k = fold (beta k) 25) (q : Row) :
    suffix q = fold (fun k => a k * q (k+4) + b k * q (k+5)) 196 := by
  rw [suffix,fold_eq,fold_eq]
  change (∑ n ∈ range (196*25), pair q q (100+n)) = _
  rw [split_rows (pair q q)]
  apply sum_congr rfl
  intro k hk
  obtain ⟨ha,hb⟩ := h k (mem_range.mp hk)
  rw [ha,hb,fold_eq,fold_eq,sum_mul,sum_mul,←sum_add_distrib]
  exact sum_congr rfl fun r hr => factor q (mem_range.mp hk) (mem_range.mp hr)

def duo (p q : Row) (n : ℕ) :=
  saved n * (wL n * min (val p n 0) (val q n 0) + wR n * min (val p n 1) (val q n 1))

theorem duo_eq {n : ℕ} (hn : n < 5000) (p q : Row) : duo p q n = pair p q n := by
  rw [duo,saved_eq hn,pair]

def near (p q : Row) (j : ℕ) := fold (fun n =>
  if n < j then duo p p n else if n = j then duo p q n else duo q q n) 100

theorem near_eq (p q : Row) (j : ℕ) : near p q j = front p q j := by
  rw [near,front,fold_eq,fold_eq]
  exact sum_congr rfl fun n hn => by
    have hx := mem_range.mp hn
    simp only [act,duo_eq (show n < 5000 by omega)]
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
