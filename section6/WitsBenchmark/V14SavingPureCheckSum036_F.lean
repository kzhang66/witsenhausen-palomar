/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum035_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_318 : rateOK 507 4481689070337945600 1623 1 940 430335349293247510071192226306681 := Fast.rate_ok (by decide +kernel)
theorem computed_319 : rateOK 507 4055199966844568064 1090 1 2037 411595088933164500159167320203003 := Fast.rate_ok (by decide +kernel)
theorem pay508 : paidTo 508 := nextLine pay507 ⟨receipt computed_319 (by decide +kernel), receipt computed_318 (by decide +kernel), receipt computed_318 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
