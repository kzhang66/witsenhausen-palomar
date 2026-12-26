/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKTrueTable

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => 2*x*cheb (n+1) x-cheb n x

theorem cheb_cont (n : ℕ) : Continuous (cheb n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more n ih ik =>
    simp only [show cheb (n+2) = fun x => 2*x*cheb (n+1) x-cheb n x by funext;rw [cheb]]
    fun_prop

theorem recur (n : ℕ) (x : ℝ) :
    cheb (n+2) x = 2*x*cheb (n+1) x-cheb n x := by rw [cheb]

theorem cheb_mirror (n : ℕ) (x : ℝ) : cheb n (-x) = (-1:ℝ)^n*cheb n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n ih ik =>
    rw [recur,recur,ih,ik,pow_succ,pow_succ];ring

theorem cheb_one (n : ℕ) : cheb n 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih ik => rw [cheb,ih,ik];ring

theorem cheb_energy (n : ℕ) (x : ℝ) :
    cheb n x^2+cheb (n+1) x^2-2*x*cheb n x*cheb (n+1) x = 1-x^2 := by
  induction n with
  | zero => rw [cheb,cheb];ring
  | succ n ih =>
    rw [recur n x]
    linarith only [ih]

theorem cheb_bounded (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |cheb n x| ≤ 1 := by
  rcases hx.eq_or_lt with h|h
  · rcases le_total 0 x with he|he
    · rw [abs_of_nonneg he] at h
      rw [h,cheb_one,abs_one]
    · rw [abs_of_nonpos he] at h
      rw [show x = -1 by linarith,cheb_mirror,cheb_one,mul_one,abs_pow,abs_neg,abs_one,one_pow]
  have hi : 0 < 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have he : (1-x^2)*cheb n x^2 ≤ (1-x^2)*1^2 := by
    linarith only [cheb_energy n x,sq_nonneg (cheb (n+1) x - x*cheb n x)]
  exact (sq_le_sq.mp ((mul_le_mul_iff_of_pos_left hi).mp he)).trans_eq abs_one

end Wits.Gaussian.V13.FixedPath
