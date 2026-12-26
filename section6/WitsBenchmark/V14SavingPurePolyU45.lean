/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU42

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_45 : costs 45 := by decide +kernel
theorem price_46 : costs 46 := by decide +kernel
theorem price_47 : costs 47 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
