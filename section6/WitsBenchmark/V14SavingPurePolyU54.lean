/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU51

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_54 : costs 54 := by decide +kernel
theorem price_55 : costs 55 := by decide +kernel
theorem price_56 : costs 56 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
