/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU54

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_57 : costs 57 := by decide +kernel
theorem price_58 : costs 58 := by decide +kernel
theorem price_59 : costs 59 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
