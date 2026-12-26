/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU45

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_48 : costs 48 := by decide +kernel
theorem price_49 : costs 49 := by decide +kernel
theorem price_50 : costs 50 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
