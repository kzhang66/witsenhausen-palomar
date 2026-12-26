/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum006_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_268 : rateOK 462 2117000016612623616 1602 2 454 278633097807020135595825820149750 := Fast.rate_ok (by decide +kernel)
theorem pay463 : paidTo 463 := nextLine pay462 ⟨receipt computed_268 (by decide +kernel), receipt computed_268 (by decide +kernel), receipt computed_268 (by decide +kernel)⟩
theorem computed_269 : rateOK 463 2117000016612623616 1574 2 484 275254259885032399428561560678940 := Fast.rate_ok (by decide +kernel)
theorem pay464 : paidTo 464 := nextLine pay463 ⟨receipt computed_269 (by decide +kernel), receipt computed_269 (by decide +kernel), receipt computed_269 (by decide +kernel)⟩
theorem computed_270 : rateOK 464 2117000016612623616 1516 2 544 271894334768050992214073712027730 := Fast.rate_ok (by decide +kernel)
theorem pay465 : paidTo 465 := nextLine pay464 ⟨receipt computed_270 (by decide +kernel), receipt computed_270 (by decide +kernel), receipt computed_270 (by decide +kernel)⟩
theorem computed_271 : rateOK 465 2117000016612623616 1650 1 818 537111575592012559782656213983192 := Fast.rate_ok (by decide +kernel)
theorem pay466 : paidTo 466 := nextLine pay465 ⟨receipt computed_271 (by decide +kernel), receipt computed_271 (by decide +kernel), receipt computed_271 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
