/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU27

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_30 : costs 30 := by decide +kernel
theorem price_31 : costs 31 := by decide +kernel
theorem price_32 : costs 32 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
