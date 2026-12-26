/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81Light_M
public import WitsBenchmark.V14PhaseFast3Raw

@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 50000 in
theorem center_nearest : rawRows3.all check64 = true := by decide +kernel

end Wits.Gaussian.V14.Phase
