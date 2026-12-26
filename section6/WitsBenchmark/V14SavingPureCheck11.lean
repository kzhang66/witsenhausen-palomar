/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck10

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through8704 : ∀ i < 8704, Sound i := more (k:=256) through8448 (by decide +kernel)
theorem through8960 : ∀ i < 8960, Sound i := more (k:=256) through8704 (by decide +kernel)
theorem through9216 : ∀ i < 9216, Sound i := more (k:=256) through8960 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
