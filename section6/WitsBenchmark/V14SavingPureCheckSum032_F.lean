/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum031_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_313 : rateOK 502 4055199966844568064 1040 1 2126 441582916935404189227115332620734 := Fast.rate_ok (by decide +kernel)
theorem pay503 : paidTo 503 := nextLine pay502 ⟨receipt computed_313 (by decide +kernel), receipt computed_313 (by decide +kernel), receipt computed_313 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
