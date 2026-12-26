/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum028_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_308 : rateOK 497 3857425530696873472 1467 1 1243 462724478292420134437269915969525 := Fast.rate_ok (by decide +kernel)
theorem pay498 : paidTo 498 := nextLine pay497 ⟨receipt computed_308 (by decide +kernel), receipt computed_308 (by decide +kernel), receipt computed_308 (by decide +kernel)⟩
theorem computed_309 : rateOK 498 4055199966844568064 990 1 2218 466940011932271182540327103966678 := Fast.rate_ok (by decide +kernel)
theorem pay499 : paidTo 499 := nextLine pay498 ⟨receipt computed_309 (by decide +kernel), receipt computed_309 (by decide +kernel), receipt computed_309 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
