/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck13

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through11008 : ∀ i < 11008, Sound i := more (k:=256) through10752 (by decide +kernel)
theorem through11264 : ∀ i < 11264, Sound i := more (k:=256) through11008 (by decide +kernel)
theorem through11520 : ∀ i < 11520, Sound i := more (k:=256) through11264 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
