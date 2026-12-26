/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck12

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through10240 : ∀ i < 10240, Sound i := more (k:=256) through9984 (by decide +kernel)
theorem through10496 : ∀ i < 10496, Sound i := more (k:=256) through10240 (by decide +kernel)
theorem through10752 : ∀ i < 10752, Sound i := more (k:=256) through10496 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
