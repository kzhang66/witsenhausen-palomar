/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYReduced

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


set_option exponentiation.threshold 1000 in
theorem small_phi {z : ℝ} (hz : 34 ≤ |z|) :
    0 ≤ gauss z ∧ gauss z ≤ 1/10^250 := by
  have hn := norm_pos
  have hu : -(z^2/2) ≤ -(578:ℝ) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤34) hz 2
    rw [sq_abs] at hh
    linarith only [hh]
  rw [gauss]
  refine ⟨by positivity,(mul_le_mul density_limit (Real.exp_le_exp.mpr hu) (by positivity)
    (by norm_num)).trans ?_⟩
  rw [Real.exp_neg,show (578:ℝ)=(578:ℕ)*1 by norm_num,Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7182818283) Real.exp_one_gt_d9.le 578))
    (by norm_num)).trans ?_
  norm_num

theorem gaussian_power (z : ℝ) :
    gauss z = unitFactor * Real.exp (localExp z)^(2^11:ℕ) := by
  rw [gauss,←Real.exp_nat_mul,localExp]
  congr 2
  norm_num
  ring

theorem phase_power (x : ℝ) : Real.exp x = Real.exp (x/1024)^(2^10:ℕ) := by
  rw [←Real.exp_nat_mul]
  congr 1
  norm_num
  ring

theorem exp_lower_nat (n : ℕ) :
    (2.718:ℝ)^n ≤ Real.exp n := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.718)
    (lt_trans (by norm_num) Real.exp_one_gt_d9).le n
  rwa [←Real.exp_nat_mul,mul_one] at h

theorem mesh_135 : 2*10^5/(Real.exp (2*Real.pi*135*0.084)-1) < 3/10^26 := by
  have he := (exp_lower_nat 71).trans (Real.exp_le_exp.mpr
    (show (71:ℕ) ≤ 2*Real.pi*135*0.084 by norm_num;linarith [Real.pi_gt_d2]))
  norm_num at he
  rw [div_lt_iff₀ (by linarith only [he] : (0:ℝ)<Real.exp (2*Real.pi*135*0.084)-1)]
  linarith only [he]

theorem mesh_125 : 2*10^18/(Real.exp (2*Real.pi*125*0.084)-1) < 1/10^10 := by
  have he : (2.718:ℝ)^65*(0.5+1) ≤ Real.exp (2*Real.pi*125*0.084) := by
    refine le_trans (mul_le_mul (exp_lower_nat 65) (Real.add_one_le_exp 0.5)
      (by norm_num) (by positivity)) ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    norm_num
    linarith [Real.pi_gt_d2]
  norm_num at he
  rw [div_lt_iff₀ (by linarith only [he] : (0:ℝ)<Real.exp (2*Real.pi*125*0.084)-1)]
  linarith only [he]

end Wits.Gaussian.V13.FixedPath
