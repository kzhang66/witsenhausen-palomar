/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum027_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_306 : rateOK 496 3490342957461751296 1640 1 889 447196822352934426700350667331981 := Fast.rate_ok (by decide +kernel)
theorem computed_307 : rateOK 496 3857425530696873472 1543 1 1084 469067304138796330685642413401112 := Fast.rate_ok (by decide +kernel)
theorem pay497 : paidTo 497 := nextLine pay496 ⟨receipt computed_306 (by decide +kernel), receipt computed_306 (by decide +kernel), receipt computed_307 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
