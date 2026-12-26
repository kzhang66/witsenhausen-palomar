/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureGauss6

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 320000000
set_option maxRecDepth 11000
set_option Elab.async false
theorem gRange7 : inspectAll (fun j => decide (cdfOK (559+j))) 57 = true := by decide +kernel
end Wits.Gaussian.V14.Saving.Hard.Price.Acc
