/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck11

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through9472 : ∀ i < 9472, Sound i := more (k:=256) through9216 (by decide +kernel)
theorem through9728 : ∀ i < 9728, Sound i := more (k:=256) through9472 (by decide +kernel)
theorem through9984 : ∀ i < 9984, Sound i := more (k:=256) through9728 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
