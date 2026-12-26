/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck05

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through4864 : ∀ i < 4864, Sound i := more (k:=256) through4608 (by decide +kernel)
theorem through5120 : ∀ i < 5120, Sound i := more (k:=256) through4864 (by decide +kernel)
theorem through5376 : ∀ i < 5376, Sound i := more (k:=256) through5120 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
