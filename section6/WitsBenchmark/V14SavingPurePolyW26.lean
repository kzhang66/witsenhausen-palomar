/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyW25

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem weight_26 : rightWeights 26 := by decide +kernel
theorem cost_26 : ∀ j : Fin 66, chargeTest 26 j := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
