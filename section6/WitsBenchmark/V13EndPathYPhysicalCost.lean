/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYDebit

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

def finalReceiver (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (y : ℝ) :=
  whole θ v (fun _ x => T x*gauss (y-T x)) / whole θ v (fun _ x => gauss (y-T x))
def finalCost (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) :=
  whole θ v (fun _ x => 0.04*(T x-x)^2) +
    ∫ y, whole θ v (fun _ x =>
      (T x-finalReceiver θ v T y)^2*gauss (y-T x))

theorem final_identity (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) :
    physicalF θ v T 1 = finalCost θ v T := by
  simp only [physicalF,finalCost,weightedReceiver,finalReceiver,onPath,one_mul,add_sub_cancel]

include ht hv h₀ h₇ h₁ in
theorem conditional_E25 (hm : Measurable T) (ha : permitted θ v T L)
    (hr : phaseResiduals θ) (hi : allInclusions θ v) (hs : phaseCurvature)
    (he : |deriv phaseCost pinned| ≤ 2e-21) :
    phaseCost pinned-2.782e-27 ≤ finalCost θ v T := by
  rw [←final_identity]
  exact inner_debit ht hv h₀ h₇ h₁ hm ha hr hi hs he

end Wits.Gaussian.V13.FixedPath
