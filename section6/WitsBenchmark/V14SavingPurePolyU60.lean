/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU57

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_60 : costs 60 := by decide +kernel
theorem price_61 : costs 61 := by decide +kernel
theorem price_62 : costs 62 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
