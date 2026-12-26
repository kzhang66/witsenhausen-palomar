/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU09

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_12 : costs 12 := by decide +kernel
theorem price_13 : costs 13 := by decide +kernel
theorem price_14 : costs 14 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
