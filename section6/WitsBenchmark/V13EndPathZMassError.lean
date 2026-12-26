/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZQuadrature
public import WitsBenchmark.V13EndPathZAnalyticSource

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


variable {t : Fin 14 → ℝ}

theorem mass_transform (hl : 0 < spanW t i) :
    referenceW (sourceW t i) = cellMass t i := by
  let f := fun x => unitFactor/5*sourceShape x
  have hh : spanW t i/2 ≠ 0 := by positivity
  have h₁ : spanW t i/2*(-1)+(t i.succ+t i.castSucc)/2 = t i.castSucc := by
    unfold spanW;ring
  have h₂ : spanW t i/2*1+(t i.succ+t i.castSucc)/2 = t i.succ := by
    unfold spanW;ring
  change (∫ z in (-1:ℝ)..1, spanW t i/2*f (spanW t i/2*z+(t i.succ+t i.castSucc)/2)) =
    ∫ x in t i.castSucc..t i.succ, f x
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f hh,
    h₁,h₂,smul_eq_mul,mul_inv_cancel_left₀ hh]

theorem mass_error (hl : 0 < spanW t i) (hu : spanW t i < 9.04) :
    |discreteW (sourceW t i)-cellMass t i| < 1/10^47 := by
  rw [←mass_transform hl]
  exact (disk_error (source_disk hl hu)).trans_lt (by norm_num [ruleBudget])

theorem nominal_mass_error (i : Fin 13) :
    |discreteW (sourceW cutRef i)-cellMass cutRef i| < 1/10^47 := by
  have hw := width_center i
  apply mass_error <;> unfold spanW <;> linarith

theorem phase_mass_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    |discreteW (sourceW (phaseCut θ) i)-cellMass (phaseCut θ) i| < 1/10^47 :=
  mass_error ((by norm_num : (0:ℝ)<6.58).trans (lengths ht i).1) (lengths ht i).2

theorem perturbed_width (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) : 0 < spanW (displaced θ v) i := sub_pos.mpr (proper_interval ht hv i)

theorem nominal_width (i : Fin 13) : 0 < spanW cutRef i :=
  (by norm_num : (0:ℝ)<6.581).trans_le (width_center i).1

theorem mass_change (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) :
    0.9953*cellMass cutRef i ≤ cellMass (displaced θ v) i ∧
    cellMass (displaced θ v) i ≤ 1.0047*cellMass cutRef i := by
  have hp : ∀ z, 0 < sourceW cutRef i z := by
    intro z
    have ha := nominal_width i
    have hn := norm_pos
    unfold sourceW sourceShape
    positivity
  have hi (t : Fin 14 → ℝ) : IntervalIntegrable (sourceW t i) volume (-1:ℝ) 1 :=
    Continuous.intervalIntegrable (by unfold sourceW sourceShape pointW;fun_prop) _ _
  rw [←mass_transform (nominal_width i),←mass_transform (perturbed_width ht hv i)]
  unfold referenceW
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  constructor
  · refine intervalIntegral.integral_mono_on (by norm_num) ((hi _).const_mul _) (hi _) ?_
    intro z hz
    exact ((lt_div_iff₀ (hp z)).mp (source_ratio ht hv (abs_le.mpr hz) i).1).le
  · refine intervalIntegral.integral_mono_on (by norm_num) (hi _) ((hi _).const_mul _) ?_
    intro z hz
    exact ((div_lt_iff₀ (hp z)).mp (source_ratio ht hv (abs_le.mpr hz) i).2).le

end Wits.Gaussian.V13.FixedPath
