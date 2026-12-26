/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck01

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through1792 : ∀ i < 1792, Sound i := more (k:=256) through1536 (by decide +kernel)
theorem through2048 : ∀ i < 2048, Sound i := more (k:=256) through1792 (by decide +kernel)
theorem through2304 : ∀ i < 2304, Sound i := more (k:=256) through2048 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
