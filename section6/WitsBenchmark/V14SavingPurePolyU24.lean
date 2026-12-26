/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU21

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_24 : costs 24 := by decide +kernel
theorem price_25 : costs 25 := by decide +kernel
theorem price_26 : costs 26 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
