/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleAngle_M
public import WitsBenchmark.PracHorner

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Local.Numbers

theorem exp_43_lo (h : |x| ≤ 1) : partialSum x 44 ≤ exp x := by
  have hh := (abs_le.mp (Real.exp_bound h (by decide : 0 < 45))).1
  rw [show 45=44+1 by rfl,Finset.sum_range_succ] at hh
  have he : |x|^45 * (↑(45:ℕ).succ / (↑(45:ℕ).factorial * (↑(45:ℕ):ℝ))) ≤
      x^44/(↑(44:ℕ).factorial:ℝ) := by
    have hp : |x|^45 ≤ x^44 := by
      rw [show 45=44+1 by rfl,pow_succ]
      have hs : |x|^44=x^44 := Even.pow_abs (by decide : Even 44) _
      rw [hs]
      exact mul_le_of_le_one_right (by positivity) h
    apply (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤
      (↑(45:ℕ).succ / (↑(45:ℕ).factorial * (↑(45:ℕ):ℝ))))).trans
    rw [div_eq_mul_inv (x^44)]
    exact mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (by positivity)
  unfold partialSum
  change -(|x|^45 * (↑(45:ℕ).succ / (↑(45:ℕ).factorial * (↑(45:ℕ):ℝ)))) ≤
    exp x - ((∑ m ∈ Finset.range 44, x^m/(m.factorial:ℝ)) + x^44/(↑(44:ℕ).factorial:ℝ)) at hh
  linarith only [hh,he]

theorem exp_43_hi (h : |x| ≤ 0.2) : exp x < partialSum x 44 + unitErr := by
  have hh := (abs_le.mp (Real.exp_bound (h.trans (by norm_num : (0.2:ℝ) ≤ 1))
    (by decide : 0 < 44))).2
  have hp := pow_le_pow_left₀ (abs_nonneg _) h 44
  have he := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤
    (↑(44:ℕ).succ / (↑(44:ℕ).factorial * (↑(44:ℕ):ℝ))))
  have hu : (0.2:ℝ)^44 * (↑(44:ℕ).succ / (↑(44:ℕ).factorial * (↑(44:ℕ):ℝ))) < unitErr := by
    norm_num [S,unitErr,Nat.factorial]
  unfold partialSum
  exact sub_lt_iff_lt_add'.mp ((hh.trans he).trans_lt hu)

end Wits.Gaussian.Reference.Rule
