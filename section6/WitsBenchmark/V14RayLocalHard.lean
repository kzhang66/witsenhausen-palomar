/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayLocalTest

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
set_option maxHeartbeats 30000000
theorem closest_price : test false 3 35 = true := by decide +kernel
theorem closest_neighbor : test false 8 25 = true := by decide +kernel
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
