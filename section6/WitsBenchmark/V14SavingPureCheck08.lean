/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck07

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through6400 : ∀ i < 6400, Sound i := more (k:=256) through6144 (by decide +kernel)
theorem through6656 : ∀ i < 6656, Sound i := more (k:=256) through6400 (by decide +kernel)
theorem through6912 : ∀ i < 6912, Sound i := more (k:=256) through6656 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
