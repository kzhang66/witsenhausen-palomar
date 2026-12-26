/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum034_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_317 : rateOK 506 4055199966844568064 1042 1 2133 417444880605098380253170917446548 := Fast.rate_ok (by decide +kernel)
theorem pay507 : paidTo 507 := nextLine pay506 ⟨receipt computed_317 (by decide +kernel), receipt computed_317 (by decide +kernel), receipt computed_317 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
