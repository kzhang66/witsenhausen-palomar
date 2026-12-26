/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundOps
public import WitsBenchmark.PracBoundFast

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

def mixN (x : ℝ) : ℕ → ℕ → ℝ
  | 0,k => gm k
  | n+1,k => x*mixN x n k+mixN x n (k+1)

theorem mix_succ (x : ℝ) (n k : ℕ) : mixN x (n+1) k = x*mixN x n k+mixN x n (k+1) := by rw [mixN]

theorem mix_mean (x : ℝ) (n k : ℕ) :
    Avg (fun z => z^k*(x+z)^n) (mixN x n k) := by
  induction n generalizing k with
  | zero => simpa [mixN] using gm_mean k
  | succ n ih =>
    apply (((ih k).scale x).plus (ih (k+1))).congr _ (by rw [mixN])
    intro z
    rw [pow_succ,pow_succ]
    ring

theorem mix_stein (x : ℝ) (n k : ℕ) :
    mixN x n (k+1) = (k:ℝ)*mixN x n (k-1)+(n:ℝ)*mixN x (n-1) k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [mixN,gm]
    | succ k =>
      simp only [mixN,gm,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,
        Nat.cast_zero,Nat.cast_one,zero_mul,add_zero]
  | succ n ih =>
    rw [mixN,ih k,ih (k+1),Nat.add_sub_cancel,Nat.add_sub_cancel]
    cases k with
    | zero =>
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.cast_zero,zero_mul,zero_add,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
        rw [mix_succ x n 0]
        ring
    | succ k =>
      rw [Nat.add_sub_cancel,mix_succ x n k]
      cases n with
      | zero => simp; ring
      | succ n =>
        simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
        rw [mix_succ x n (k+1)]
        ring

theorem mix_next (x : ℝ) (n : ℕ) :
    mixN x (n+2) 0 = x*mixN x (n+1) 0+((n:ℝ)+1)*mixN x n 0 := by
  rw [mixN,mix_stein x (n+1) 0]
  simp

end Wits.Gaussian.Local.Low.Probe
