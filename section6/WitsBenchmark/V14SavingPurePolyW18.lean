/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyW17

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem weight_18 : rightWeights 18 := by decide +kernel
theorem cost_18 : ∀ j : Fin 66, chargeTest 18 j := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
