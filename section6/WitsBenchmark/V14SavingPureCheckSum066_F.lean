/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum065_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_372 : rateOK 546 10485569724727255040 1666 1 907 357193844874235839915724572752169 := Fast.rate_ok (by decide +kernel)
theorem computed_373 : rateOK 546 11588346719223052288 1107 1 2065 373588806526130456511622434192117 := Fast.rate_ok (by decide +kernel)
theorem pay547 : paidTo 547 := nextLine pay546 ⟨receipt computed_372 (by decide +kernel), receipt computed_372 (by decide +kernel), receipt computed_373 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
