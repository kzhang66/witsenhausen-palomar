/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum033_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_316 : rateOK 505 4055199966844568064 1071 1 2070 423367799344829036881736306311885 := Fast.rate_ok (by decide +kernel)
theorem pay506 : paidTo 506 := nextLine pay505 ⟨receipt computed_316 (by decide +kernel), receipt computed_316 (by decide +kernel), receipt computed_316 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
