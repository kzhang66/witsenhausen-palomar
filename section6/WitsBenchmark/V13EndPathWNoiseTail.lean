/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWApplications

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}


def outside60 (y : ℝ) := (Ici (0:ℝ)).indicator (fun t => Real.exp (-(12*t))) (y-60)
def twoSided60 (y : ℝ) := outside60 y+outside60 (-y)

theorem outside_integral : Integrable outside60 ∧ (∫ y, outside60 y) = 1/12 := by
  have he : (∫ y, outside60 y) = 1/12 := by
    unfold outside60
    rw [integral_sub_right_eq_self _ 60,integral_indicator measurableSet_Ici,
      ←Measure.restrict_congr_set Ioi_ae_eq_Ici]
    have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ)<(↑(0:ℕ)+1) by norm_num)
      (show (0:ℝ)<12 by norm_num)
    rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right] at hh
    norm_num [Nat.factorial] at hh
    simpa only [neg_mul] using hh
  refine ⟨?_,he⟩
  by_contra h
  linarith [integral_undef h]

theorem both_tails :
    Integrable twoSided60 ∧ (∫ y, twoSided60 y) = 1/6 := by
  obtain ⟨hi,he⟩ := outside_integral
  refine ⟨hi.add hi.comp_neg,?_⟩
  unfold twoSided60
  rw [integral_add hi hi.comp_neg,integral_neg_eq_self,he]
  norm_num

theorem outside_nonnegative (y : ℝ) : 0 ≤ outside60 y :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem full_decay (hy : 60 ≤ |y|) :
    Real.exp (-(12*(|y|-60))) ≤ twoSided60 y := by
  have he : outside60 |y| = Real.exp (-(12*(|y|-60))) :=
    indicator_of_mem (mem_Ici.mpr (sub_nonneg.mpr hy)) _
  rw [←he,twoSided60]
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (outside_nonnegative _)
  · rw [abs_of_nonpos h];exact le_add_of_nonneg_left (outside_nonnegative _)

theorem exp_tail15 : Real.exp (-112) ≤ 1/10^48 := by
  rw [Real.exp_neg,show (112:ℝ)=(112:ℕ)*1 by norm_num,Real.exp_nat_mul,one_div]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    ((by norm_num : (10:ℝ)^48 ≤ 2.7182818283^112).trans
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _))

theorem decay15 (hy : 60 ≤ |y|) (hu : |u| ≤ 45) :
    gauss (y-u)*Real.exp (3*(|y|-60)) ≤ (0.4/10^48)*twoSided60 y := by
  have hh : |y|-45 ≤ |y-u| := by linarith [abs_sub_abs_le_abs_sub y u]
  have hw := pow_le_pow_left₀ (by linarith : 0 ≤ |y|-45) hh 2
  rw [sq_abs] at hw
  have he : -( (y-u)^2/2)+3*(|y|-60) ≤ -112 + -(12*(|y|-60)) := by
    nlinarith only [hw,sq_nonneg (|y|-60)]
  rw [gauss,mul_assoc,←Real.exp_add]
  refine (mul_le_mul density_limit (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
    (by norm_num)).trans ?_
  rw [Real.exp_add,show (0.4:ℝ)/10^48=0.4*(1/10^48) by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul exp_tail15 (full_decay hy)
    (Real.exp_pos _).le (by norm_num)) (by norm_num)

end Wits.Gaussian.V13.FixedPath
