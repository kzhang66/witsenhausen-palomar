/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWTotals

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


theorem displayed_boundary (ht : |θ-pinned| ≤ 0.000000035) :
    |totalCostTerm true false θ-totalCostTerm true true θ| ≤
       12*(4*10^4)*2*200^2*120*(6/10^47) := by
  exact (sum_switch_errors ht true).trans (by norm_num)

theorem full_refit_statement (ht : |θ-pinned| ≤ 0.000000035) :
    ((∀ y, gridDensity θ y*|gridFit θ y-nominalReceiver θ y| < 6/10^47) ∧
      (∀ i : Fin 13, ∀ x, (x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) →
       ∀ y, |y| ≤ 60 → sourcePdf x*gauss (y-realSignal θ i x) ≤ 200*gridDensity θ y)) ∧
    |exactBody true θ-totalBody true true θ| < 1/10^33 ∧
    |totalCostTerm true false θ-totalCostTerm true true θ| < 1/10^33 ∧
    |force0 θ-sampledForce θ| < 1/10^31 :=
  ⟨⟨physical_refit ht,fun i _ he _ hy => boundary_ratio ht i he hy⟩,residual_errors ht⟩

end Wits.Gaussian.V13.FixedPath
