/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWRefit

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


def nominalReceiver (θ y : ℝ) :=
  (∑ i, ∫ x in phaseCut θ i.castSucc..phaseCut θ i.succ,
    sourcePdf x * (realSignal θ i x*gauss (y-realSignal θ i x))) /
  (∑ i, ∫ x in phaseCut θ i.castSucc..phaseCut θ i.succ,
    sourcePdf x * gauss (y-realSignal θ i x))

theorem nominal_change (ht : |θ-pinned| ≤ 0.000000035) (g : ℝ → ℝ) (i : Fin 13) :
    (∫ x in phaseCut θ i.castSucc..phaseCut θ i.succ, sourcePdf x * g (realSignal θ i x)) =
    referenceW (fun t => sourceW (phaseCut θ) i t*g (cellSeries θ i t)) := by
  let a := phaseLength θ i/2
  let b := (phaseCut θ i.succ+phaseCut θ i.castSucc)/2
  let f := fun x => sourcePdf x*g (realSignal θ i x)
  have hp := width_pos ht i
  have hh : a ≠ 0 := by unfold a;positivity
  have h₁ : a*(-1)+b = phaseCut θ i.castSucc := by unfold a b phaseLength;ring
  have h₂ : a*1+b = phaseCut θ i.succ := by unfold a b phaseLength;ring
  have he : (∫ t in (-1:ℝ)..1, a*f (a*t+b)) =
      ∫ x in phaseCut θ i.castSucc..phaseCut θ i.succ, f x := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add f hh,
      h₁,h₂,smul_eq_mul,mul_inv_cancel_left₀ hh]
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro t _
  change a*(sourcePdf (pointW (phaseCut θ) i t)*g (realSignal θ i (pointW (phaseCut θ) i t))) =
    (a*sourcePdf (pointW (phaseCut θ) i t))*g (cellSeries θ i t)
  rw [from_cell ht,mul_assoc]

theorem fit_is_physical (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) :
    nominalReceiver θ y = fitted0 θ y := by
  unfold nominalReceiver fitted0 density0 moment0
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [nominal_change ht (fun u => u*gauss (y-u))]
    refine intervalIntegral.integral_congr ?_
    intro t _
    simp only [rowMass]
    ring
  · exact Finset.sum_congr rfl fun i _ => nominal_change ht (fun u => gauss (y-u)) i

theorem physical_refit (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) :
    gridDensity θ y * |gridFit θ y-nominalReceiver θ y| < 6/10^47 := by
  rw [fit_is_physical ht]
  exact refit_bound ht y

end Wits.Gaussian.V13.FixedPath
