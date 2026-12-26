/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum020_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_294 : rateOK 488 2857651118063092224 1034 1 2116 456052151794052034619141232705975 := Fast.rate_ok (by decide +kernel)
theorem pay489 : paidTo 489 := nextLine pay488 ⟨receipt computed_294 (by decide +kernel), receipt computed_294 (by decide +kernel), receipt computed_294 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
