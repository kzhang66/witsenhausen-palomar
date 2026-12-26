/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum078_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_397 : rateOK 564 16444646771096537088 1577 1 1121 331369306224580628283323149398613 := Fast.rate_ok (by decide +kernel)
theorem pay565 : paidTo 565 := nextLine pay564 ⟨receipt computed_397 (by decide +kernel), receipt computed_397 (by decide +kernel), receipt computed_397 (by decide +kernel)⟩
theorem computed_398 : rateOK 565 16444646771096537088 1176 1 1960 326385212492153384573406812087204 := Fast.rate_ok (by decide +kernel)
theorem pay566 : paidTo 566 := nextLine pay565 ⟨receipt computed_398 (by decide +kernel), receipt computed_398 (by decide +kernel), receipt computed_398 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
