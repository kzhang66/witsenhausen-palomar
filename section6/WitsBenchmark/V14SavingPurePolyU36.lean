/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU33

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_36 : costs 36 := by decide +kernel
theorem price_37 : costs 37 := by decide +kernel
theorem price_38 : costs 38 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
