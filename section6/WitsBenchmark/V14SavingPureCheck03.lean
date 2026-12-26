/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck02

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through2560 : ∀ i < 2560, Sound i := more (k:=256) through2304 (by decide +kernel)
theorem through2816 : ∀ i < 2816, Sound i := more (k:=256) through2560 (by decide +kernel)
theorem through3072 : ∀ i < 3072, Sound i := more (k:=256) through2816 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
