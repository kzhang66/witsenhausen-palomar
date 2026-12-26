/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZRule

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


set_option maxRecDepth 75000
set_option maxHeartbeats 320000000
set_option Elab.async false

theorem moments_checked : ∀ k : Fin 96, passes k.val := by decide +kernel

end Wits.Gaussian.V13.FixedPath
