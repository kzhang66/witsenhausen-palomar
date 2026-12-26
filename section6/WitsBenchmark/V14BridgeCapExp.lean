/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCapIntegers
public import WitsBenchmark.PracRuleConstant

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Estimate
open Reference
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
variable {r x : ℝ}
def units (a : ℕ) := (a:ℝ)/(scale:ℝ)
theorem scaled_pos : (0:ℝ) < scale := by norm_num [scale]

theorem twice_le (n : ℕ) : units (twice n) ≤ units n ^ 2 := by
  have h : ((n*n/scale:ℕ):ℝ) * (scale:ℝ) ≤ (n:ℝ)*(n:ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self (n*n) scale)
  rw [units,units,twice,div_pow,sq (scale:ℝ),← div_div, sq]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ scaled_pos).mpr h) scaled_pos.le

theorem raise_le (n k : ℕ) : units (raise k n) ≤ units n ^ (2^k) := by
  induction k generalizing n with
  | zero => simp [raise]
  | succ k ih =>
    rw [raise, pow_succ',pow_mul]
    exact (ih _).trans (pow_le_pow_left₀ (div_nonneg (by positivity) scaled_pos.le) (twice_le n) _)

theorem first_le (c : ℕ) : units (start c) ≤ Real.exp (((c:ℝ)/1000)^2/50/(2^40)) := by
  let a := scale*c^2/(50000000*2^40)
  have h : (a:ℝ)*(50000000*2^40:ℝ) ≤ (scale:ℝ)*(c:ℝ)^2 := by
    exact_mod_cast (Nat.div_mul_le_self (scale*c^2) (50000000*2^40))
  apply le_trans _ (Real.add_one_le_exp _)
  change (((scale+a:ℕ):ℝ)/(scale:ℝ)) ≤ _
  rw [div_le_iff₀ scaled_pos,Nat.cast_add]
  linarith only [h]

theorem down_le (c : ℕ) : units (down c) ≤ Real.exp (((c:ℝ)/1000)^2/50) := by
  refine (raise_le _ _).trans ((pow_le_pow_left₀ (div_nonneg (by positivity) scaled_pos.le)
    (first_le c) _).trans ?_)
  rw [←Real.exp_nat_mul]
  push_cast
  apply Real.exp_le_exp.mpr
  exact le_of_eq (by ring)

theorem normal : unitFactor ≤ 398942281/10^9 := by
  refine Rule.precise_constant.2.2.trans ?_
  norm_num [Rule.C,Rule.unitErr,Rule.S]
end Wits.Gaussian.V14.RayProof.Midpoint.Estimate
