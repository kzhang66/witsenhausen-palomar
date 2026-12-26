/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU48

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_51 : costs 51 := by decide +kernel
theorem price_52 : costs 52 := by decide +kernel
theorem price_53 : costs 53 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
