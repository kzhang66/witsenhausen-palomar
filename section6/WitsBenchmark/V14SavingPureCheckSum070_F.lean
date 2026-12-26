/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum069_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_379 : rateOK 552 11588346719223052288 1448 1 1376 341508698422034596677314920613701 := Fast.rate_ok (by decide +kernel)
theorem pay553 : paidTo 553 := nextLine pay552 ⟨receipt computed_379 (by decide +kernel), receipt computed_379 (by decide +kernel), receipt computed_379 (by decide +kernel)⟩
theorem computed_380 : rateOK 553 11588346719223052288 1061 1 2178 336411096112057857235653972197474 := Fast.rate_ok (by decide +kernel)
theorem pay554 : paidTo 554 := nextLine pay553 ⟨receipt computed_380 (by decide +kernel), receipt computed_380 (by decide +kernel), receipt computed_380 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
