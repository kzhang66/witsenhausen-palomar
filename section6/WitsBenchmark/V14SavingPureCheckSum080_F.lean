/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum079_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_399 : rateOK 566 16444646771096537088 1553 1 1176 321409522182234581567032328711022 := Fast.rate_ok (by decide +kernel)
theorem pay567 : paidTo 567 := nextLine pay566 ⟨receipt computed_399 (by decide +kernel), receipt computed_399 (by decide +kernel), receipt computed_399 (by decide +kernel)⟩
theorem computed_400 : rateOK 567 16444646771096537088 1209 1 1896 316542706632893680696301588207898 := Fast.rate_ok (by decide +kernel)
theorem pay568 : paidTo 568 := nextLine pay567 ⟨receipt computed_400 (by decide +kernel), receipt computed_400 (by decide +kernel), receipt computed_400 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
