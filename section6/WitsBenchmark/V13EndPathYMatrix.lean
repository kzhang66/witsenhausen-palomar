/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYCentre_M
public import WitsBenchmark.V13EndPathYTight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def qLift (i : Fin 13) (k : Fin 11) :=
  (atIndex (liftRows i) k.val:ℝ)/liftScale
def unitLift (i : Fin 13) (k : Fin 11) := qLift i k/lam k

theorem lift_scale_pos : 0 < (liftScale:ℝ) := by norm_num [liftScale]
theorem lam_scale_pos : 0 < (lambdaUnit:ℝ) := by norm_num [lambdaUnit]
theorem q_scale_pos : 0 < (qScale:ℝ) := by norm_num [qScale]

theorem lam_num_pos (k : Fin 11) : 0 < lambdaN k := by
  by_contra! he
  have hh := lam_pos k
  rw [lam,Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_div] at hh
  exact lt_irrefl _ hh

theorem q_abs (i : Fin 13) (k : Fin 11) : |qLift i k| = (qInt i k:ℝ)/liftScale := by
  rw [qLift,qInt,abs_div,abs_of_pos lift_scale_pos,Nat.cast_natAbs,Int.cast_abs]

theorem lift_difference (i j : Fin 13) (k : Fin 11) :
    |qLift i k-qLift j k|/lam k < 1.33*10^8 := by
  let b := atIndex (liftRows i) k.val-atIndex (liftRows j) k.val
  have hh : (b.natAbs:ℝ)*lambdaUnit < 133*10^6*(liftScale:ℝ)*lambdaN k := by
    exact_mod_cast check_differences i j k
  simp only [b,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] at hh
  rw [div_lt_iff₀ (lam_pos k),qLift,qLift,←sub_div,abs_div,abs_of_pos lift_scale_pos,
    lam,←mul_div_assoc,div_lt_div_iff₀ lift_scale_pos lam_scale_pos]
  linarith only [hh]

theorem unit_abs (i : Fin 13) (k : Fin 11) :
    |unitLift i k| = (qInt i k:ℝ)*lambdaUnit/((liftScale:ℝ)*lambdaN k) := by
  rw [unitLift,abs_div,q_abs,abs_of_pos (lam_pos k),lam,div_div_eq_mul_div,div_mul_eq_mul_div,←div_mul_eq_div_div]

end Wits.Gaussian.V13.FixedPath
