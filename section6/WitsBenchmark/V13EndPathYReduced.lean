/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYCentre_M
public import WitsBenchmark.V13EndPathZConstants

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def partialExp (x : ℝ) (n : ℕ) := ∑ j ∈ Finset.range n, x^j/(j.factorial:ℝ)
def localExp (z : ℝ) := -(z^2)/4096
theorem narrow_exp {z : ℝ} (hz : |z| ≤ 34) : |localExp z| < 0.284 := by
  rw [localExp,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<4096)]
  have he := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at he
  linarith only [he]

theorem factorial_allowance :
    Real.exp 0.284 * 0.284^18 / (Nat.factorial 18:ℝ) < 1/10^23 := by
  have hh := Real.exp_bound_div_one_sub_of_interval (by norm_num : 0 ≤ (0.284:ℝ)) (by norm_num)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
    (by positivity)).trans_lt ?_
  norm_num [Nat.factorial]

theorem kernel_series {z : ℝ} (hz : |z| ≤ 34) :
    |Real.exp (localExp z) - partialExp (localExp z) 18| ≤
      Real.exp 0.284 * 0.284^18 / (Nat.factorial 18:ℝ) := by
  have hh := narrow_exp hz
  refine (Real.exp_bound (hh.le.trans (by norm_num)) (by decide : 0 < 18)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hh.le 18) (by positivity)).trans ?_
  norm_num [Nat.factorial]
  linarith only [Real.add_one_le_exp 0.284]

set_option exponentiation.threshold 1000 in
theorem series_430 {x : ℝ} (hx : x ∈ Icc (-100:ℝ) 0) :
    |x/1024| < 0.098 ∧ |Real.exp (x/1024) - partialExp (x/1024) 83| < 1/2^430 := by
  have hh : |x/1024| < 0.098 := by
    rw [abs_lt];constructor <;> linarith [hx.1,hx.2]
  refine ⟨hh,(Real.exp_bound (hh.le.trans (by norm_num)) (by decide : 0 < 83)).trans_lt ?_⟩
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hh.le 83) (by positivity)).trans_lt ?_
  norm_num [Nat.factorial]

theorem normal_hull :
    0.3989422804014326 < unitFactor ∧ unitFactor < 0.3989422804014328 := by
  obtain ⟨hl,hu⟩ := normal_bracket
  exact ⟨lt_of_lt_of_le (by norm_num [normalN,normalScale]) hl,
    lt_of_le_of_lt hu (by norm_num [normalN,normalScale])⟩

end Wits.Gaussian.V13.FixedPath
