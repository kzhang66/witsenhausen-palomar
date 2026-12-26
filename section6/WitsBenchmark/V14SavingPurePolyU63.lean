/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU60

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_63 : costs 63 := by decide +kernel
theorem price_64 : costs 64 := by decide +kernel
theorem price_65 : costs 65 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
