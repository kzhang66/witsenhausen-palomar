/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAASum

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

theorem scaled_fit (θ : ℝ) (k : ℤ) (hp : 0 < approxMass θ k) :
    fit430 θ k = sf430 (approxMean θ k/approxMass θ k) := by
  rw [scaled_mass,lt_div_iff₀ (pow_pos d430_pos _),zero_mul] at hp
  have hs := d430_pos
  rw [fit430,sf430,scaled_mean,scaled_mass,←floor_divided (Int.cast_pos.mp hp)]
  congr 1
  field_simp

theorem phase_orthogonal (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) :
    ∑ i, ∑ j, singleDensity θ y i j*(nodeSignal θ i j-gridFit θ y) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  change (∑ i, ∑ j, singleDensity θ y i j * nodeSignal θ i j) - gridDensity θ y * gridFit θ y = 0
  rw [gridFit,mul_div_cancel₀ _ (grid_pos ht y).ne',sub_self]

theorem centered_mean (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60)
    (i : Fin 13) (j : Fin 48) :
    |column430 θ k i j*(val430 (sf430 (nodeSignal θ i j))-gridFit θ (grid135 k))-
      singleDensity θ (grid135 k) i j*(nodeSignal θ i j-gridFit θ (grid135 k))| ≤ 181/10^115 := by
  have he : |nodeSignal θ i j-gridFit θ (grid135 k)| ≤ 90 := (abs_sub _ _).trans
    ((add_le_add (grid_amplitude ht i j).le (grid_fit_range ht _)).trans (by norm_num))
  refine (abs_sub_le _ (column430 θ k i j*(nodeSignal θ i j-gridFit θ (grid135 k))) _).trans ?_
  rw [←mul_sub,sub_sub_sub_cancel_right,←sub_mul,abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (column430_range ht hk i j) (phase_width _) (abs_nonneg _)
    (by norm_num)) (mul_le_mul (column430_error ht hk i j) he (abs_nonneg _)
    (by norm_num))).trans ?_
  linarith only [eps430_tiny]

theorem mean430_error (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    |approxMean θ k/approxMass θ k-gridFit θ (grid135 k)| ≤ 2/10^31 := by
  have hm := (computed_positive ht hk).1
  have hp : 0 < approxMass θ k := lt_trans (by norm_num) hm
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hh := norm624 (centered_mean ht hk)
  simp only [Finset.sum_sub_distrib] at hh
  rw [phase_orthogonal ht _,sub_zero] at hh
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul] at hh
  exact hh.trans (by linarith only [hm])

theorem posterior430 (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    |val430 (fit430 θ k)-gridFit θ (grid135 k)| < 1/10^30 := by
  have hp := (computed_positive ht hk).1
  rw [scaled_fit θ k (lt_trans (by norm_num) hp)]
  refine (abs_sub_le _ (approxMean θ k/approxMass θ k) _).trans_lt ?_
  exact (add_le_add (phase_width _) (mean430_error ht hk)).trans_lt
    (by linarith only [eps430_tiny])

end Wits.Gaussian.V13.FixedPath
