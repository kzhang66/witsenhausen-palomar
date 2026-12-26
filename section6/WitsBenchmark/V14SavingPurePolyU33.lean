/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU30

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_33 : costs 33 := by decide +kernel
theorem price_34 : costs 34 := by decide +kernel
theorem price_35 : costs 35 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
