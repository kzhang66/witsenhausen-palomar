/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck08

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through7168 : ∀ i < 7168, Sound i := more (k:=256) through6912 (by decide +kernel)
theorem through7424 : ∀ i < 7424, Sound i := more (k:=256) through7168 (by decide +kernel)
theorem through7680 : ∀ i < 7680, Sound i := more (k:=256) through7424 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
