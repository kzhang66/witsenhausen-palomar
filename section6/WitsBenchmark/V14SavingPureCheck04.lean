/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheck03

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem through3328 : ∀ i < 3328, Sound i := more (k:=256) through3072 (by decide +kernel)
theorem through3584 : ∀ i < 3584, Sound i := more (k:=256) through3328 (by decide +kernel)
theorem through3840 : ∀ i < 3840, Sound i := more (k:=256) through3584 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price
