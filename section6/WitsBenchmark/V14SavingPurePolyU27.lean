/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU24

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_27 : costs 27 := by decide +kernel
theorem price_28 : costs 28 := by decide +kernel
theorem price_29 : costs 29 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
