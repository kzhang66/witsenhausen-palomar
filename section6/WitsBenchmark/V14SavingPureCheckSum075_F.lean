/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum074_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_389 : rateOK 558 12807103782662631424 1694 1 868 325336841871857337654405302261219 := Fast.rate_ok (by decide +kernel)
theorem computed_390 : rateOK 558 15642631884187672576 1644 1 965 355091762201267709342037268027766 := Fast.rate_ok (by decide +kernel)
theorem pay559 : paidTo 559 := nextLine pay558 ⟨receipt computed_389 (by decide +kernel), receipt computed_389 (by decide +kernel), receipt computed_390 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
