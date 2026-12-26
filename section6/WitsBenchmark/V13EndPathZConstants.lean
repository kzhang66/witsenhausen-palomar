/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZFactors

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


theorem basis_factor :
    Real.sqrt (1+0.00061*46^2*Real.exp (45*46*0.00061)) < 2.36 := by
  have he : Real.exp (45*46*0.00061) ≤
      2.7182818286*(1/(1-0.002627))^100 := by
    rw [show (45*46*0.00061:ℝ) = 1+(100:ℕ)*0.002627 by norm_num,Real.exp_add,Real.exp_nat_mul]
    exact mul_le_mul Real.exp_one_lt_d9.le
      (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) 100)
      (by positivity) (by norm_num)
  rw [Real.sqrt_lt' (by norm_num)]
  refine lt_of_le_of_lt (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left he (by norm_num))) ?_
  norm_num

theorem envelope_exp {a : ℝ} (ha : a ≤ 15.82^2/50) : Real.exp a < 160 := by
  have hu := Real.exp_le_exp.mpr (ha.trans (by norm_num : (15.82:ℝ)^2/50 ≤ (5:ℕ)*1+0.01))
  rw [Real.exp_add,Real.exp_nat_mul] at hu
  refine hu.trans_lt ((mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le
    Real.exp_one_lt_d9.le 5) (Real.exp_bound_div_one_sub_of_interval (by norm_num)
      (by norm_num)) (by positivity) (by norm_num)).trans_lt ?_)
  norm_num

theorem density_limit : unitFactor ≤ 0.4 := by
  have hu := Discrete.normal_units.2
  norm_num [Discrete.cMax, Discrete.units] at hu
  linarith

end Wits.Gaussian.V13.FixedPath
