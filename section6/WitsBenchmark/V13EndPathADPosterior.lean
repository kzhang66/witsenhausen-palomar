/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADSizes
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem fit_phase_deriv (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    HasDerivAt (fun t => fitted0 t y) (fitPrime θ y) θ := by
  have h := (wide_den ht y).ne'
  refine HasDerivAt.congr_deriv (by simpa only [] using! (mom_phase_deriv θ y).fun_div (den_phase_deriv θ y) h) (Eq.symm ?_)
  unfold fitPrime fitted0
  field_simp

theorem relative_phase_bound {g : Fin 13 → ℝ → ℝ} {B : ℝ} (hc : ∀ i, Continuous (g i))
    (hb : ∀ i x, |x| ≤ 1 → |g i x| ≤ B*rowMass θ y i x) :
    |∑ i, referenceW (g i)| ≤ B*density0 θ y := by
  rw [density0,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  unfold referenceW
  rw [←intervalIntegral.integral_const_mul]
  exact (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
    (intervalIntegral.integral_mono_on (by norm_num) ((hc i).abs.intervalIntegrable _ _)
      ((continuous_const.mul (mass_cont θ y i)).intervalIntegrable _ _)
        (fun x hx => hb i x (abs_le.mpr hx)))

theorem wide_fit (ht : |θ-pinned| ≤ 0.004) (y : ℝ) : |fitted0 θ y| ≤ 45 := by
  rw [fitted0,abs_div,abs_of_pos (wide_den ht y),div_le_iff₀ (wide_den ht y)]
  refine relative_phase_bound (g:=fun i x => rowMass θ y i x*cellSeries θ i x)
    (fun i => (mass_cont θ y i).mul (series_cont θ i)) (fun i x hx => ?_)
  rw [abs_mul,abs_of_pos (wide_pos ht y i x),mul_comm]
  exact mul_le_mul_of_nonneg_right (phase_sizes ht hx i).2.2.2.1 (wide_pos ht y i x).le

theorem phase_receiver_cont (ht : |θ-pinned| ≤ 0.004) : Continuous (fitted0 θ) := by
  have hd : Continuous (density0 θ) := by
    unfold density0 referenceW
    refine continuous_finsetSum _ fun i _ =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f:=fun y => rowMass θ y i)
        (argP_cont continuous_const continuous_fst continuous_snd i) _ _
  have hm : Continuous (moment0 θ) := by
    unfold moment0 referenceW
    refine continuous_finsetSum _ fun i _ =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f:=fun y x => rowMass θ y i x * cellSeries θ i x)
        ((argP_cont continuous_const continuous_fst continuous_snd i).mul
          ((series_cont θ i).comp continuous_snd)) _ _
  exact hm.div hd fun y => (wide_den ht y).ne'

end Wits.Gaussian.V13.FixedPath
