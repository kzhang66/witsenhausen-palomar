/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck00_M

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through1024 : ∀ i < 1024, Sound i := more (k:=256) through768 (by decide +kernel)
theorem through1280 : ∀ i < 1280, Sound i := more (k:=256) through1024 (by decide +kernel)
theorem through1536 : ∀ i < 1536, Sound i := more (k:=256) through1280 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
