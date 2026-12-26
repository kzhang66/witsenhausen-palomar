/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU15

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_18 : costs 18 := by decide +kernel
theorem price_19 : costs 19 := by decide +kernel
theorem price_20 : costs 20 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
