/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum051_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_346 : rateOK 527 7389056098930440192 1648 1 911 404702037992474606868247407682776 := Fast.rate_ok (by decide +kernel)
theorem computed_347 : rateOK 527 6359819522601654272 1634 1 950 378639743036237507880315819135596 := Fast.rate_ok (by decide +kernel)
theorem pay528 : paidTo 528 := nextLine pay527 ⟨receipt computed_347 (by decide +kernel), receipt computed_346 (by decide +kernel), receipt computed_346 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
