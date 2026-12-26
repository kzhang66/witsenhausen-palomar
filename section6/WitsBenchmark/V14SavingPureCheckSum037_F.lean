/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum036_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_320 : rateOK 508 4263114515168705024 1475 1 1250 415194747116800941477635906770567 := Fast.rate_ok (by decide +kernel)
theorem pay509 : paidTo 509 := nextLine pay508 ⟨receipt computed_320 (by decide +kernel), receipt computed_320 (by decide +kernel), receipt computed_320 (by decide +kernel)⟩
theorem computed_321 : rateOK 509 4953032424394980352 1651 1 880 437423855686471165120545857212251 := Fast.rate_ok (by decide +kernel)
theorem computed_322 : rateOK 509 4263114515168705024 1562 1 1073 409248306421505910344422287942854 := Fast.rate_ok (by decide +kernel)
theorem pay510 : paidTo 510 := nextLine pay509 ⟨receipt computed_322 (by decide +kernel), receipt computed_321 (by decide +kernel), receipt computed_321 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
