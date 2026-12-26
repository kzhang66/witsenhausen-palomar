/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum023_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_298 : rateOK 491 3320116922736462336 1638 1 883 468166136872770944131332108062301 := Fast.rate_ok (by decide +kernel)
theorem computed_299 : rateOK 491 3004166023946357248 1529 1 1113 447827509618457769667920397832401 := Fast.rate_ok (by decide +kernel)
theorem pay492 : paidTo 492 := nextLine pay491 ⟨receipt computed_299 (by decide +kernel), receipt computed_298 (by decide +kernel), receipt computed_298 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
