/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum040_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_329 : rateOK 513 5206979827179707392 1510 1 1181 423559713259108692585964418905277 := Fast.rate_ok (by decide +kernel)
theorem pay514 : paidTo 514 := nextLine pay513 ⟨receipt computed_329 (by decide +kernel), receipt computed_329 (by decide +kernel), receipt computed_329 (by decide +kernel)⟩
theorem computed_330 : rateOK 514 5473947391727049728 1512 1 1178 427103067564220033581507515402531 := Fast.rate_ok (by decide +kernel)
theorem pay515 : paidTo 515 := nextLine pay514 ⟨receipt computed_330 (by decide +kernel), receipt computed_330 (by decide +kernel), receipt computed_330 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
