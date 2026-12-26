/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAColumn

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem norm624 {f : Fin 13 → Fin 48 → ℝ} {c : ℝ} (h : ∀ i j, |f i j| ≤ c) :
    |∑ i, ∑ j, f i j| ≤ 624*c := by
  have he (i) : |∑ j, f i j| ≤ 48*c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h i j).trans ?_)
    norm_num
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => he i).trans ?_)
  norm_num
  linarith

theorem scaled_mass (θ : ℝ) (k : ℤ) :
    approxMass θ k = (mass430 θ k:ℝ)/(d430:ℝ)^2 := by
  unfold approxMass mass430 column430 entry430 val430
  simp only [Int.cast_sum,Int.cast_mul,Finset.sum_div,div_mul_div_comm,pow_two]

theorem scaled_mean (θ : ℝ) (k : ℤ) :
    approxMean θ k = (mean430 θ k:ℝ)/(d430:ℝ)^3 := by
  unfold approxMean mean430 column430 entry430 val430
  simp only [Int.cast_sum,Int.cast_mul,Finset.sum_div,div_mul_div_comm,pow_succ,pow_zero,one_mul]

theorem mass430_error (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    |approxMass θ k-gridDensity θ (grid135 k)| ≤ 624*(2/10^115) := by
  unfold approxMass gridDensity
  simp only [←Finset.sum_sub_distrib]
  exact norm624 (column430_error ht hk)

theorem exp182 : 8/10^80 < Real.exp (-182) := by
  rw [Real.exp_neg,←one_div,lt_div_iff₀ (Real.exp_pos _)]
  have h : Real.exp 182 ≤ (2.72:ℝ)^182 := by
    rw [show (182:ℝ)=(182:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8/10^80)).trans_lt ?_
  norm_num

theorem computed_positive (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    7/10^80 < approxMass θ k ∧ (d430:ℤ)^2 < mass430 θ k*10^80 := by
  have hp : 7/10^80 < approxMass θ k := by
    linarith only [exp182,phase_density ht hk,(abs_le.mp (mass430_error ht hk)).1]
  refine ⟨hp,?_⟩
  rw [scaled_mass,lt_div_iff₀ (pow_pos d430_pos _)] at hp
  have he : (d430:ℝ)^2 < (mass430 θ k:ℝ)*10^80 := by linarith only [hp,sq_nonneg (d430:ℝ)]
  exact_mod_cast he

end Wits.Gaussian.V13.FixedPath
