/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck09

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through7936 : ∀ i < 7936, Sound i := more (k:=256) through7680 (by decide +kernel)
theorem through8192 : ∀ i < 8192, Sound i := more (k:=256) through7936 (by decide +kernel)
theorem through8448 : ∀ i < 8448, Sound i := more (k:=256) through8192 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
