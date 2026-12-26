/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABDerivative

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

def sampleError7 (f : ℝ → ℝ) (y : Fin 7 → ℝ) (e : ℝ) : Prop :=
  ∀ j, |y j-fineRow f (sample7 j)| ≤ e

theorem value_at_r (h : DiskBound f F (10^8)) (hr : |r| ≤ 1) :
    |fineRow f r-poly7 (coef7 F) r| < 1/10^26 := by
  have hh := fine_value_tail h hr
  rw [←Fin.sum_univ_eq_sum_range] at hh
  exact hh

theorem derivative_control (hp : ∀ j, |p j-q j| ≤ e) (hr : |r| ≤ 1) :
    |dpoly7 p r-dpoly7 q r| ≤ 7*(6*e) := by
  rw [dpoly7,dpoly7,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _ : Fin 7, 6*e) ?_ (by simp))
  refine Finset.sum_le_sum fun j _ => ?_
  rw [←sub_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j.val),abs_pow,mul_comm (6:ℝ)]
  have hn : (j.val:ℝ) ≤ 6 := by exact_mod_cast (show j.val ≤ 6 by omega)
  exact mul_le_mul (hp j) ((mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (abs_nonneg _) hr)).trans hn) (by positivity) ((abs_nonneg _).trans (hp j))

theorem solved_coeff (h : DiskBound f F (10^8)) (hy : sampleError7 f y e) (i : Fin 7) :
    |solve7 y i-coef7 F i| ≤ 150*(e+1/10^26) := by
  have he := (abs_nonneg _).trans (hy 0)
  exact solve7_stability (by positivity) (fun j =>
    (abs_sub_le _ (fineRow f (sample7 j)) _).trans
      (add_le_add (hy j) (value_at_r h (sample_radius j)).le)) i

theorem row_allowance (h : DiskBound f F (10^8)) (hy : sampleError7 f y (1/10^24))
    (hr : |r| ≤ 1) : |fineRow f r-poly7 (solve7 y) r| < 4/10^20 := by
  have hh := poly7_control (solved_coeff h hy) hr
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ (poly7 (coef7 F) r) _).trans_lt
    ((add_le_add (value_at_r h hr).le hh).trans_lt (by norm_num))

theorem force_allowance (h : DiskBound f F (10^8)) (hy : sampleError7 f y (1/10^21))
    (hr : |r| ≤ 1) : |deriv (fineRow f) r-dpoly7 (solve7 y) r| < 1/10^16 := by
  have hh := derivative_control (solved_coeff h hy) hr
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ (dpoly7 (coef7 F) r) _).trans_lt
    ((add_le_add (fine_deriv_tail h hr).le hh).trans_lt (by norm_num))

end Wits.Gaussian.V13.FixedPath
