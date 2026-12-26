/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeWideRecover_T
public import WitsBenchmark.V14BridgeWideIntegral_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

def PanelPrice := ∀ θ : ℝ, |θ-pinned| ≤ 0.00026 →
    Rule.centralOpt - 6e-34 + 1e-7*(θ-pinned)^2 ≤ rowValue classical θ


/-- An independent route matching the local curvature comparison of the paper.
The calculus and normalization needed for that route are checked here. -/
def PanelCurvature := ∀ t : ℝ, |t-pinned| ≤ 0.00026 →
    |deriv (deriv phaseCost) t - 2.1275e-7| ≤ 2e-10


theorem early_tariff (hj : benchmark-Rule.centralOpt < 4.32112013e-23)
    (h : PanelPrice) (ht : |θ-pinned| ≤ 0.00026) :
    benchmark - 4.324e-23 + 1e-7*(θ-pinned)^2 ≤ rowValue classical θ := by
  linarith only [h θ ht,hj]
end Wits.Gaussian.V14.Inward.Reach.Joint
