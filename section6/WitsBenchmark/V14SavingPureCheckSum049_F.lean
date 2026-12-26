/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum048_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_340 : rateOK 524 6359819522601654272 1653 1 902 395253758697738301025525424485320 := Fast.rate_ok (by decide +kernel)
theorem computed_341 : rateOK 524 5754602676005571584 1148 1 1950 378434382144341248877643099468388 := Fast.rate_ok (by decide +kernel)
theorem pay525 : paidTo 525 := nextLine pay524 ⟨receipt computed_341 (by decide +kernel), receipt computed_340 (by decide +kernel), receipt computed_340 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
