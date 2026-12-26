/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADDerivative

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem phase_force_polynomial (ht : |θ-pinned| ≤ 0.000000035) :
    |deriv (deriv phaseCost) θ*0.000000035-dpoly7 force7 (unscale θ)| < 1/10^16 := by
  have he := (phase_tail_full ht).2
  have hp := force_slope truncForce_disk (fun _ h => (truncForce_error h).trans (by norm_num))
    (sweep_back ht).1
  rw [abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add he hp).trans_lt (by norm_num))

theorem phase_of_test (hs : forceTest) :
    phaseCurvature ∧ |deriv phaseCost pinned| ≤ 2e-21 := by
  refine curvature_from_samples truncForce_disk (fun _ h => (truncForce_error h).trans
    (by norm_num)) ?_ (phase_first_variation (by norm_num)).deriv hs
  intro s ht
  have hh := ht.trans_lt (by norm_num : (0.000000035:ℝ)<0.004)
  exact ⟨(phase_first_variation hh).differentiableAt,(phase_second_variation hh).differentiableAt,
    (phase_tail_full ht).2⟩

theorem nominal_E24_tests (hf : forceTest) (hr : residualTest)
    (ht : |θ-pinned| ≤ 0.000000035) :
    |deriv phaseCost pinned| ≤ 5/10^18 ∧
    2/10^7 ≤ deriv (deriv phaseCost) θ ∧ phaseResiduals θ := by
  obtain ⟨hs,he⟩ := phase_of_test hf
  exact ⟨he.trans (by norm_num),le_trans (by norm_num) (hs θ ht).2.2,residuals_of_test ht hr⟩

theorem E25_remaining {T : ℝ → ℝ} {L : Fin 13 → ℝ}
    (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (h₀ : v 0 = 0) (h₇ : v 7 = 0) (h₁ : v 13 = 0)
    (hm : Measurable T) (ha : permitted θ v T L) (hi : allInclusions θ v)
    (hf : forceTest) (hr : residualTest) :
    phaseCost pinned-2.782e-27 ≤ finalCost θ v T := by
  obtain ⟨hs,he⟩ := phase_of_test hf
  exact conditional_E25 ht hv h₀ h₇ h₁ hm ha (residuals_of_test ht hr) hi hs he

end Wits.Gaussian.V13.FixedPath
