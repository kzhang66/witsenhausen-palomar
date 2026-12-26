/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADGapFormula

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem truncForce_diff (ht : |θ-pinned| ≤ 0.004) :
    DifferentiableAt ℝ truncForce θ :=
  (cForce_diff (disk_real ht)).hasDerivAt.real_of_complex.differentiableAt

theorem tail_exact (ht : |θ-pinned| < 0.004) :
    HasDerivAt (fun t => force0 t-truncForce t) (dTail θ) θ := by
  obtain ⟨r,hr,hh⟩ := wide_nearby ht
  apply (tailSum_diff ht).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds θ hr] with t hp
  rw [force0_split (hh t hp),add_sub_cancel_left]

theorem full_force_diff (ht : |θ-pinned| < 0.004) :
    HasDerivAt force0 (deriv truncForce θ+dTail θ) θ := by
  have h := (truncForce_diff ht.le).hasDerivAt.fun_add (tail_exact ht)
  simp only [add_sub_cancel] at h
  exact h

theorem tail_rate_error (ht : |θ-pinned| < 0.004) :
    |deriv force0 θ-deriv truncForce θ| ≤ 14/10^38 ∧
    |deriv (fun t => force0 t-truncForce t) θ| < 1/10^31 := by
  rw [(full_force_diff ht).deriv,add_sub_cancel_left,(tail_exact ht).deriv]
  exact ⟨dTail_bound ht.le,(dTail_bound ht.le).trans_lt (by norm_num)⟩

theorem force_rescaled (ht : |θ-pinned| ≤ 0.000000035) :
    |deriv (fun x => truncForce (sweep x)) (unscale θ)-
      deriv force0 θ*0.000000035| ≤ 1/10^30 := by
  have hh := ht.trans_lt (by norm_num : (0.000000035:ℝ)<0.004)
  have hs : HasDerivAt sweep 0.000000035 (unscale θ) := by
    simpa only [sweep,mul_one] using!
      (((hasDerivAt_id' (unscale θ)).const_mul 0.000000035).const_add pinned)
  have he := (sweep_back ht).2
  have hd := truncForce_diff (θ:=sweep (unscale θ)) (by rw [he];exact hh.le)
  have ha := hd.hasDerivAt.comp (unscale θ) hs
  rw [he] at ha
  change |deriv (truncForce ∘ sweep) (unscale θ)-deriv force0 θ*0.000000035| ≤ _
  rw [ha.deriv,←sub_mul,abs_mul,abs_sub_comm,
    abs_of_pos (by norm_num : (0:ℝ)<0.000000035)]
  exact (mul_le_mul_of_nonneg_right (tail_rate_error hh).1 (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
