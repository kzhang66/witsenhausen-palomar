/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum077_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_395 : rateOK 562 16444646771096537088 1590 1 1088 341604692922225605270645205672031 := Fast.rate_ok (by decide +kernel)
theorem pay563 : paidTo 563 := nextLine pay562 ⟨receipt computed_395 (by decide +kernel), receipt computed_395 (by decide +kernel), receipt computed_395 (by decide +kernel)⟩
theorem computed_396 : rateOK 563 16444646771096537088 1178 1 1950 336500685829638750574902964270219 := Fast.rate_ok (by decide +kernel)
theorem pay564 : paidTo 564 := nextLine pay563 ⟨receipt computed_396 (by decide +kernel), receipt computed_396 (by decide +kernel), receipt computed_396 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
