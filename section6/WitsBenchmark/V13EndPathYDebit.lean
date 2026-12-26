/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYTighter

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
  (h₀ : v 0 = 0) (h₇ : v 7 = 0) (h₁ : v 13 = 0)

def phaseCurvature : Prop :=
  ∀ s, |s-pinned| ≤ 0.000000035 →
    DifferentiableAt ℝ phaseCost s ∧ DifferentiableAt ℝ (deriv phaseCost) s ∧
    2.09e-7 ≤ deriv (deriv phaseCost) s

include ht in
theorem inside_phase (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |pinned+x*(θ-pinned)-pinned| ≤ 0.000000035 := by
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans ht

include ht hv in
theorem actual_curvature (hm : Measurable T) (ha : permitted θ v T L) :
    Variation.Curvature (physicalF θ v T) (0.08*actualW θ v T^2) := by
  intro x hx
  rw [←cost_formula ht hv hm ha,actualW,
    Real.sq_sqrt (show 0 ≤ travelSq θ v T from integral_nonneg (fun _ => sq_nonneg _))]
  obtain ⟨h₁,h₂⟩ := fixed_second_exists ht hv hm ha x
  exact ⟨h₁,h₂,all_profile_curvature ht hv hm ha x hx⟩

include ht hv h₀ h₇ h₁ in
theorem inner_sharp (hm : Measurable T) (ha : permitted θ v T L)
    (hr : phaseResiduals θ) (hi : allInclusions θ v) (hs : phaseCurvature)
    (he : |deriv phaseCost pinned| ≤ 2e-21) :
    phaseCost pinned + Fine.sharp |θ-pinned| (actualV θ v) (actualW θ v T) ≤
      physicalF θ v T 1 := by
  obtain ⟨hl,hu⟩ := speed_bounds ht hv h₇
  have hL := sharp_switch ht hv h₀ h₇ h₁ hr hi
  have hF := sharp_direction ht hv h₀ h₇ h₁ hm ha hr hi
  rw [show rowLimit = Fine.η by norm_num [rowLimit,Fine.η],
    show seamLimit = Fine.ζ by norm_num [seamLimit,Fine.ζ]] at hL
  rw [show rowLimit = Fine.η by norm_num [rowLimit,Fine.η]] at hF
  refine Fine.from_tighter_variations (j:=phaseCost) (d:=pinned) (s:=θ)
    (fun x hx => hs _ (inside_phase ht x hx)) he (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hu hl ?_ ?_ ?_ hL hF (actual_curvature ht hv hm ha)
    (phase_zero θ v) (join_cost θ v T)
  · exact (Real.sq_sqrt (by positivity)).le
  · exact (Real.sq_sqrt (by positivity)).le
  · rw [mul_pow]

include ht hv h₀ h₇ h₁ in
theorem inner_debit (hm : Measurable T) (ha : permitted θ v T L)
    (hr : phaseResiduals θ) (hi : allInclusions θ v) (hs : phaseCurvature)
    (he : |deriv phaseCost pinned| ≤ 2e-21) :
    phaseCost pinned-2.782e-27 ≤ physicalF θ v T 1 :=
  Fine.cor_S13_2 (inner_sharp ht hv h₀ h₇ h₁ hm ha hr hi hs he)

end Wits.Gaussian.V13.FixedPath
