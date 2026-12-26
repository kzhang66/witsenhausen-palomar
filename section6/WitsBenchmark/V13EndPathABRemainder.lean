/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABValues_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

theorem Tvalue_diff (F : ℂ → ℂ) (n : ℕ) (r : ℝ) : HasDerivAt (Tvalue F n) (Trate F n r) r := by
  simpa only [mul_one] using! (((hasDerivAt_id' r).pow n).const_mul (Taylor7c F n))

theorem dyadic_count (k : ℕ) : ((k:ℝ)+7) ≤ 7*2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,Nat.cast_nonneg (α:=ℝ) k]

theorem tail_major (h : DiskBound f F (10^8)) (k : ℕ) (hr : |r| ≤ 2) :
    ‖Trate F (k+7) r‖ ≤ (10^8*phaseRatio^7*7*2^6)*(4*phaseRatio)^k := by
  have hb := bound_Tc h (k+7)
  have hn : ((k+7:ℕ):ℝ) ≤ 7*2^k := by simpa using dyadic_count k
  rw [Trate,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (k+7))]
  have hp : 0 < phaseRatio := by norm_num [phaseRatio]
  refine (mul_le_mul hb (mul_le_mul hn (pow_le_pow_left₀ (abs_nonneg _) hr _)
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [show k+7-1=k+6 by omega,pow_add,pow_add,mul_pow]
  exact le_of_eq (by rw [show (4:ℝ)^k = 2^k*2^k by rw [←mul_pow];norm_num];ring)

theorem fine_major (h : DiskBound f F (10^8)) (k : ℕ) (hr : |r| ≤ 1) :
    ‖Trate F (k+7) r‖ ≤ (10^8*phaseRatio^7*7)*(2*phaseRatio)^k := by
  have hb := bound_Tc h (k+7)
  have hn : ((k+7:ℕ):ℝ) ≤ 7*2^k := by simpa using dyadic_count k
  rw [Trate,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (k+7))]
  have hp : 0 < phaseRatio := by norm_num [phaseRatio]
  refine (mul_le_mul hb ((mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (abs_nonneg _) hr)).trans hn)
    (by positivity) (by positivity)).trans ?_
  rw [pow_add,mul_pow]
  exact le_of_eq (by ring)

end Wits.Gaussian.V13.FixedPath
