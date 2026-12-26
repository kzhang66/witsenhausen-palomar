/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum057_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_356 : rateOK 536 8166169912567415808 1132 1 2000 371428213672966092880106325670275 := Fast.rate_ok (by decide +kernel)
theorem pay537 : paidTo 537 := nextLine pay536 ⟨receipt computed_356 (by decide +kernel), receipt computed_356 (by decide +kernel), receipt computed_356 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
