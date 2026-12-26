/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum029_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_310 : rateOK 499 4055199966844568064 1393 1 1397 460477815632532522884062317240726 := Fast.rate_ok (by decide +kernel)
theorem pay500 : paidTo 500 := nextLine pay499 ⟨receipt computed_310 (by decide +kernel), receipt computed_310 (by decide +kernel), receipt computed_310 (by decide +kernel)⟩
theorem computed_311 : rateOK 500 4055199966844568064 1054 1 2093 454105971936426547406748539254249 := Fast.rate_ok (by decide +kernel)
theorem pay501 : paidTo 501 := nextLine pay500 ⟨receipt computed_311 (by decide +kernel), receipt computed_311 (by decide +kernel), receipt computed_311 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
