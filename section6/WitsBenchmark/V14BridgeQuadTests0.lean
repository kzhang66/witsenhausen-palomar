/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeQuadExpo_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
set_option maxHeartbeats 180000000
theorem ok0 : valid false = true := by decide +kernel
theorem check0_lo : total false .lo ≤ 0 := by decide +kernel
theorem check0_hi : total false .hi ≤ 0 := by decide +kernel
theorem check0_sq : total false .sq ≤ 0 := by decide +kernel
theorem check0_g : total false .g ≤ 0 := by decide +kernel
end Wits.Gaussian.V14.CheckedQuad
