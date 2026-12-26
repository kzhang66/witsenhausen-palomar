/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxRecDepth 9000
set_option maxHeartbeats 6000000

def H (n : ℕ) : ℝ := ∑ j ∈ range n, 1 / ((j:ℝ)+1)
def level (n : ℕ) : ℝ :=
  (3+2*H n-1/n)/π - π/12 - π^3/1440*(1-1/(2*(n:ℝ)^2))

def upperSum : ℕ → ℕ
  | 0 => 0
  | i+1 => upperSum i + (1000000/(i+1)+1)

theorem majorize (n : ℕ) : H n ≤ (upperSum n:ℝ) / 1000000 := by
  induction n with
  | zero => simp [H,upperSum]
  | succ i ih =>
    have b : 1000000 ≤ (1000000/(i+1)+1)*(i+1) := by
      have e := Nat.mod_add_div 1000000 (i+1)
      have r := Nat.mod_lt 1000000 (Nat.succ_pos i)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (1000000/(i+1))]
      rw [Nat.add_comm ((i+1)*(1000000/(i+1)))]
      exact le_trans (le_of_eq e.symm) (Nat.add_le_add_right r.le _)
    have bb : 1 / ((i:ℝ)+1) ≤ ((1000000/(i+1)+1:ℕ):ℝ)/1000000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
      exact_mod_cast b
    rw [H,sum_range_succ,upperSum,Nat.cast_add,add_div]
    exact add_le_add ih bb

theorem numerical {n m : ℕ} {u : ℝ} (e : upperSum n = m)
    (h : 0 ≤ 3+2*(m:ℝ)/1000000-1/n)
    (h' : 0 ≤ 1-1/(2*(n:ℝ)^2))
    (hu : (3+2*(m:ℝ)/1000000-1/n)/3.14-3.14/12-
          3.14^3/1440*(1-1/(2*(n:ℝ)^2)) < u) : level n < u := by
  have hm := majorize n
  rw [e] at hm
  have q : (3+2*H n-1/n)/π ≤ (3+2*(m:ℝ)/1000000-1/n)/3.14 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ pi_pos.le)
      (div_le_div_of_nonneg_left h (by norm_num) pi_gt_d2.le)
    linarith only [hm]
  exact lt_of_le_of_lt (sub_le_sub (sub_le_sub q (div_le_div_of_nonneg_right pi_gt_d2.le (by norm_num)))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) pi_gt_d2.le 3) (by norm_num)) h')) hu

theorem level24 : level 24 < 3.1 := by
  apply numerical (m:=3775976)
  · decide +kernel
  all_goals norm_num

theorem level55 : level 55 < 3.6 := by
  apply numerical (m:=4593649)
  · decide +kernel
  all_goals norm_num

theorem level70 : level 70 < 4 := by
  apply numerical (m:=4832882)
  · decide +kernel
  all_goals norm_num

theorem level110 : level 110 < 4.1 := by
  apply numerical (m:=5282300)
  · decide +kernel
  all_goals norm_num

theorem level120 : level 120 < 4.1 := by
  apply numerical (m:=5368939)
  · decide +kernel
  all_goals norm_num

theorem level240 : level 240 < 4.6 := by
  apply numerical (m:=6060070)
  · decide +kernel
  all_goals norm_num
end Wits.Gaussian.V14.Interpolation
