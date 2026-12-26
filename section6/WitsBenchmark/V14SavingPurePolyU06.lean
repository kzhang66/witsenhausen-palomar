/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU03

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_6 : costs 6 := by decide +kernel
theorem price_7 : costs 7 := by decide +kernel
theorem price_8 : costs 8 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
