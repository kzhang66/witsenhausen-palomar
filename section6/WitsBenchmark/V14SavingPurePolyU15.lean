/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU12

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_15 : costs 15 := by decide +kernel
theorem price_16 : costs 16 := by decide +kernel
theorem price_17 : costs 17 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
