/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck06

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through5632 : ∀ i < 5632, Sound i := more (k:=256) through5376 (by decide +kernel)
theorem through5888 : ∀ i < 5888, Sound i := more (k:=256) through5632 (by decide +kernel)
theorem through6144 : ∀ i < 6144, Sound i := more (k:=256) through5888 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
