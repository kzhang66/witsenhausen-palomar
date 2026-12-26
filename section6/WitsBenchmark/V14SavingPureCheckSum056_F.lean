/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum055_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_353 : rateOK 533 8166169912567415808 1130 1 1997 388144862084913085600521104634043 := Fast.rate_ok (by decide +kernel)
theorem pay534 : paidTo 534 := nextLine pay533 ⟨receipt computed_353 (by decide +kernel), receipt computed_353 (by decide +kernel), receipt computed_353 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
