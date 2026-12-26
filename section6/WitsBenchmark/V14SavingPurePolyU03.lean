/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyCommon_M

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_3 : costs 3 := by decide +kernel
theorem price_4 : costs 4 := by decide +kernel
theorem price_5 : costs 5 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
