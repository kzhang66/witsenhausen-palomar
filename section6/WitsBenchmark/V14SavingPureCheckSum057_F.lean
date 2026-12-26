/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum056_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_354 : rateOK 534 8166169912567415808 1496 1 1243 382482869285443376974787978716153 := Fast.rate_ok (by decide +kernel)
theorem pay535 : paidTo 535 := nextLine pay534 ⟨receipt computed_354 (by decide +kernel), receipt computed_354 (by decide +kernel), receipt computed_354 (by decide +kernel)⟩
theorem computed_355 : rateOK 535 8166169912567415808 1134 1 1993 376927946028539381433253400894183 := Fast.rate_ok (by decide +kernel)
theorem pay536 : paidTo 536 := nextLine pay535 ⟨receipt computed_355 (by decide +kernel), receipt computed_355 (by decide +kernel), receipt computed_355 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
