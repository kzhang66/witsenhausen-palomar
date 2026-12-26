/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum070_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_381 : rateOK 554 12807103782662631424 1685 1 877 345638670164109428058148721531570 := Fast.rate_ok (by decide +kernel)
theorem computed_382 : rateOK 554 11588346719223052288 1559 1 1149 331346681669508588644106898283918 := Fast.rate_ok (by decide +kernel)
theorem pay555 : paidTo 555 := nextLine pay554 ⟨receipt computed_382 (by decide +kernel), receipt computed_381 (by decide +kernel), receipt computed_381 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
