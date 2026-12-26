/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck04

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through4096 : ∀ i < 4096, Sound i := more (k:=256) through3840 (by decide +kernel)
theorem through4352 : ∀ i < 4352, Sound i := more (k:=256) through4096 (by decide +kernel)
theorem through4608 : ∀ i < 4608, Sound i := more (k:=256) through4352 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
