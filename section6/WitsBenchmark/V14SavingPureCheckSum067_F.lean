/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum066_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_374 : rateOK 547 11588346719223052288 1481 1 1292 368054695543248044374571340522865 := Fast.rate_ok (by decide +kernel)
theorem pay548 : paidTo 548 := nextLine pay547 ⟨receipt computed_374 (by decide +kernel), receipt computed_374 (by decide +kernel), receipt computed_374 (by decide +kernel)⟩
theorem computed_375 : rateOK 548 11588346719223052288 1178 1 1923 362610156877416006644112289247887 := Fast.rate_ok (by decide +kernel)
theorem pay549 : paidTo 549 := nextLine pay548 ⟨receipt computed_375 (by decide +kernel), receipt computed_375 (by decide +kernel), receipt computed_375 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
