/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU06

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_9 : costs 9 := by decide +kernel
theorem price_10 : costs 10 := by decide +kernel
theorem price_11 : costs 11 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
