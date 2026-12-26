/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck14

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through11776 : ∀ i < 11776, Sound i := more (k:=256) through11520 (by decide +kernel)
theorem through11963 : ∀ i < 11963, Sound i := more (k:=187) through11776 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
