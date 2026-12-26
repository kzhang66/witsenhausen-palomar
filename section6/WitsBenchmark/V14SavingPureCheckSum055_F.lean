/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum054_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_352 : rateOK 532 8166169912567415808 1142 1 1968 393863643903810445860353538049250 := Fast.rate_ok (by decide +kernel)
theorem pay533 : paidTo 533 := nextLine pay532 ⟨receipt computed_352 (by decide +kernel), receipt computed_352 (by decide +kernel), receipt computed_352 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
