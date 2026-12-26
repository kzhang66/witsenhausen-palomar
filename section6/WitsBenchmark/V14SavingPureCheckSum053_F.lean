/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum052_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_348 : rateOK 528 7028687580589094912 1528 1 1169 390559340235555521704598067125555 := Fast.rate_ok (by decide +kernel)
theorem pay529 : paidTo 529 := nextLine pay528 ⟨receipt computed_348 (by decide +kernel), receipt computed_348 (by decide +kernel), receipt computed_348 (by decide +kernel)⟩
theorem computed_349 : rateOK 529 7389056098930440192 1544 1 1135 393568552004041360870183040348339 := Fast.rate_ok (by decide +kernel)
theorem pay530 : paidTo 530 := nextLine pay529 ⟨receipt computed_349 (by decide +kernel), receipt computed_349 (by decide +kernel), receipt computed_349 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
