/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYMatrix
public import WitsBenchmark.V13EndPathZConstants

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem q_den (k : Fin 11) : 0 < 50*unitsH*liftScale^2*lambdaN k^2 :=
  Nat.mul_pos (by decide) (pow_pos (lam_num_pos k) _)

theorem mass_cap (i : Fin 13) {m : ℝ} (hm : m ≤ massUnit*hiN i) :
    m ≤ 4*(hiN i:ℝ)/(50*unitsH) := by
  refine hm.trans ?_
  rw [massUnit]
  have hh := density_limit
  norm_num [unitsH]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (hiN i))]

theorem entry_cap (i : Fin 13) (k : Fin 11) {m : ℝ} (hm : m ≤ massUnit*hiN i) :
    m*unitLift i k^2 ≤ (qEntryN i k:ℝ)/qScale := by
  have he := EqualMix.up_le (4*hiN i*qInt i k^2*lambdaUnit^2*qScale) (q_den k)
  change _ ≤ (qEntryN i k:ℝ) at he
  push_cast at he
  refine (mul_le_mul_of_nonneg_right (mass_cap i hm) (sq_nonneg _)).trans
    ((le_of_eq ?_).trans (div_le_div_of_nonneg_right he q_scale_pos.le))
  rw [←sq_abs,unit_abs,div_pow,mul_pow,mul_pow,div_mul_div_comm,←div_mul_eq_div_div]
  rw [mul_div_mul_right _ _ q_scale_pos.ne']
  congr 1 <;> ring

theorem q_total : (∑ i, (qRowN i:ℝ))/qScale < 6.24 := by
  have hh : (100:ℝ)*(∑ i, (qRowN i:ℝ)) < 624*qScale := by exact_mod_cast check_frob
  rw [div_lt_iff₀ q_scale_pos]
  linarith only [hh]

end Wits.Gaussian.V13.FixedPath
