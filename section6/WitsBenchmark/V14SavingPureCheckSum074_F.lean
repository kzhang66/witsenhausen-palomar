/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum073_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_387 : rateOK 557 14879731724872374272 1671 1 907 352650617232746699864992913655316 := Fast.rate_ok (by decide +kernel)
theorem computed_388 : rateOK 557 12807103782662631424 1669 1 919 330496852369714408904810305513192 := Fast.rate_ok (by decide +kernel)
theorem pay558 : paidTo 558 := nextLine pay557 ⟨receipt computed_388 (by decide +kernel), receipt computed_387 (by decide +kernel), receipt computed_387 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
