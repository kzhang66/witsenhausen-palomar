/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU36

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_39 : costs 39 := by decide +kernel
theorem price_40 : costs 40 := by decide +kernel
theorem price_41 : costs 41 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
