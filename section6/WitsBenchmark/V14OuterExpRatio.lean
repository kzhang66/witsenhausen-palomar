/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGrid

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows

def fac (n : ℕ) := 20000^n * n.factorial
def power (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => power x k * (20000*(k+1)) + x^(k+1)

def units : ℕ := 10^10
def bound (u v x : ℕ) := u * fac 55 * units / (v * power x 55) + 1

theorem power_pos (x k : ℕ) : 0 < power x k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [power];positivity

theorem power_exact (x n : ℕ) :
    (power x n:ℝ) = (fac n:ℝ) * ∑ k ∈ Finset.range (n+1),
      ((x:ℝ)/20000)^k/(k.factorial:ℝ) := by
  induction n with
  | zero => simp [power,fac]
  | succ n ih =>
    rw [power,Nat.cast_add,Nat.cast_mul,Finset.sum_range_succ,mul_add (fac (n+1):ℝ),ih]
    congr 1
    · have he : fac (n+1) = fac n * (20000*(n+1)) := by
        rw [fac,fac,pow_succ,Nat.factorial_succ];ring
      rw [he];push_cast;ring
    · unfold fac
      push_cast
      rw [div_pow,div_div]
      exact (mul_div_cancel₀ _ (by positivity)).symm

theorem power_le (x : ℕ) :
    (power x 55:ℝ) ≤ (fac 55:ℝ) * Real.exp ((x:ℝ)/20000) := by
  rw [power_exact]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)

theorem quotient_bound {u v x : ℕ} (hv : 0 < v) :
    ((u:ℝ)/v) * Real.exp (-((x:ℝ)/20000)) ≤ (bound u v x:ℝ)/(units:ℝ) := by
  have hi := power_pos x 55
  have hk : u * fac 55 * units < bound u v x * (v * power x 55) := by
    rw [bound,←Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.lt_succ_self _
  have hh : (u:ℝ) * fac 55 * units ≤ (bound u v x:ℝ) * (v * (power x 55:ℝ)) := by
    exact_mod_cast hk.le
  have hu : 0 < (units:ℝ) := by norm_num [units]
  have hf : 0 < (fac 55:ℝ) := by unfold fac;positivity
  have hm := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (power_le x) (Nat.cast_nonneg v))
    (Nat.cast_nonneg (bound u v x)))
  rw [Real.exp_neg,←div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) hu]
  apply (mul_le_mul_iff_of_pos_right hf).mp
  linarith only [hm]

def pick (x : ℕ) := (x:ℝ)/100
def deficit (d w z : ℕ) := (d-z)^2-(z+w)^2

theorem deficit_eq {d w z : ℕ} (hd : 2*z+w ≤ d) :
    ((pick z + pick w)^2 - (pick d-pick z)^2)/2 = -((deficit d w z:ℝ)/20000) := by
  have hz : z+w ≤ d-z := by omega
  unfold deficit pick
  rw [Nat.cast_sub (Nat.pow_le_pow_left hz 2),Nat.cast_pow,Nat.cast_pow,
    Nat.cast_sub (by omega : z ≤ d),Nat.cast_add]
  ring

end Rows

end Wits.Gaussian.V14.Outer
