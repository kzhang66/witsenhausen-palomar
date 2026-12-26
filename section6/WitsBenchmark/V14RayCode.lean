/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCapExp

@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Estimate Finset
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
abbrev Row := ℕ → ℕ
def startNeg (c : ℕ) := Estimate.scale - (Estimate.scale*c^2/(200000000*2^40)+1)
def mass (n : ℕ) := raise 40 (startNeg (98801+2*n))
def wL (n : ℕ) := 600197599+4*n
def wR (n : ℕ) := 599802395-4*n
def val (p : Row) (n r : ℕ) :=
  (25-(n%25+r))*p (n/25) + (n%25+r)*p (n/25+1)
def pair (p q : Row) (n : ℕ) :=
  mass n * (wL n * min (val p n 0) (val q n 0) + wR n * min (val p n 1) (val q n 1))
def act (p q : Row) (j n : ℕ) :=
  if n < j then pair p p n else if n = j then pair p q n else pair q q n
def mid (p q : Row) (n : ℕ) :=
  if n < 1000 then pair p q n else pair q q n
def fold (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i v => Nat.add v (f i)) n
def suffix (q : Row) := fold (fun n => pair q q (100+n)) 4900
def front (p q : Row) (j : ℕ) := fold (act p q j) 100
def D : ℕ := 5*10^9*1200000000*2500000000
def C : ℕ := 398942280
def target : Bool → ℕ
  | false => 21503250588
  | true => 21557988283
theorem fold_eq (f : ℕ → ℕ) (n : ℕ) : fold f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    rw [sum_range_succ,←ih]
    rfl
theorem act_sum {j : ℕ} (hj : j < 90) (p q : Row) :
    (∑ n ∈ range 5000, act p q j n) = front p q j + suffix q := by
  rw [show 5000=100+4900 by decide,sum_range_add,front,suffix,fold_eq,fold_eq]
  apply congrArg (_+·)
  exact sum_congr rfl fun n _ => by simp [act,show ¬100+n<j by omega,show ¬100+n=j by omega]
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
