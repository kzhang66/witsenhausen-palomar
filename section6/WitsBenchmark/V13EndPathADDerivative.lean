/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADDecompose

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem reference_rate_split (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    referenceW (paidRate θ i) = referenceW (sourceTest false (fitted0 θ) θ i) +
      referenceW (fluxSlope θ i) + referenceW (fun x => ∫ y, postOffset θ i x y) := by
  have hf := flux_continuity ht i
  have hs := source_rate_cont ht i
  rw [←uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hf hs
  have hh := hs.intervalIntegrable (μ:=volume)
  have hj := hf.intervalIntegrable (μ:=volume)
  unfold referenceW
  rw [←intervalIntegral.integral_add hh hj,
    ←intervalIntegral.integral_add (hh.add hj) (offset_integrable ht i)]
  exact intervalIntegral.integral_congr fun x hx => point_rate_split ht i (within_unit hx)

theorem phase_first_variation (ht : |θ-pinned| < 0.004) :
    HasDerivAt phaseCost (force0 θ) θ := by
  have h := phase_raw_diff ht
  simp only [reference_rate_split ht.le,Finset.sum_add_distrib,all_flux ht.le,
    summed_offset_zero ht.le,add_zero] at h
  exact h

theorem phase_second_variation (ht : |θ-pinned| < 0.004) :
    HasDerivAt (deriv phaseCost) (deriv force0 θ) θ := by
  apply (full_force_diff ht).differentiableAt.hasDerivAt.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds θ (sub_pos.mpr ht)] with t h
  rw [Metric.mem_ball,Real.dist_eq] at h
  exact (phase_first_variation (by linarith only [h,abs_sub_le t θ pinned] :
    |t-pinned| < 0.004)).deriv

theorem phase_tail_full (ht : |θ-pinned| ≤ 0.000000035) :
    |deriv (deriv phaseCost) θ - deriv truncForce θ| < 1/10^31 ∧
    |deriv (fun x => truncForce (sweep x)) (unscale θ) -
      deriv (deriv phaseCost) θ*0.000000035| ≤ 1/10^30 := by
  have hh := ht.trans_lt (by norm_num : (0.000000035:ℝ)<0.004)
  rw [(phase_second_variation hh).deriv]
  exact ⟨(tail_rate_error hh).1.trans_lt (by norm_num),force_rescaled ht⟩

end Wits.Gaussian.V13.FixedPath
