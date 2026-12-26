/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum050_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_344 : rateOK 526 7028687580589094912 1665 1 877 401377317569512242721137556012487 := Fast.rate_ok (by decide +kernel)
theorem computed_345 : rateOK 526 6049647464412778496 1606 1 1009 375794175722005209471268879912362 := Fast.rate_ok (by decide +kernel)
theorem pay527 : paidTo 527 := nextLine pay526 ⟨receipt computed_345 (by decide +kernel), receipt computed_344 (by decide +kernel), receipt computed_344 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
