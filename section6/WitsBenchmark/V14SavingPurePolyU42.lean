/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyU39

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem price_42 : costs 42 := by decide +kernel
theorem price_43 : costs 43 := by decide +kernel
theorem price_44 : costs 44 := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
