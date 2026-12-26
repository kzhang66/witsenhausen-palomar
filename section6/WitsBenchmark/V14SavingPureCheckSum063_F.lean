/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum062_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_365 : rateOK 542 9487735836358256640 1489 1 1272 363204507057944880313254850966781 := Fast.rate_ok (by decide +kernel)
theorem pay543 : paidTo 543 := nextLine pay542 ⟨receipt computed_365 (by decide +kernel), receipt computed_365 (by decide +kernel), receipt computed_365 (by decide +kernel)⟩
theorem computed_366 : rateOK 543 9025013499433857024 1671 1 897 349597746370796402205238247177550 := Fast.rate_ok (by decide +kernel)
theorem computed_367 : rateOK 543 10485569724727255040 1644 1 944 373612788344915423089047745017682 := Fast.rate_ok (by decide +kernel)
theorem pay544 : paidTo 544 := nextLine pay543 ⟨receipt computed_366 (by decide +kernel), receipt computed_366 (by decide +kernel), receipt computed_367 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
