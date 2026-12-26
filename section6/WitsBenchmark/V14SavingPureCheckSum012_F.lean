/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum011_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_280 : rateOK 474 2339646851925934080 1520 1 1102 501832627236299054364047828279611 := Fast.rate_ok (by decide +kernel)
theorem pay475 : paidTo 475 := nextLine pay474 ⟨receipt computed_280 (by decide +kernel), receipt computed_280 (by decide +kernel), receipt computed_280 (by decide +kernel)⟩
theorem computed_281 : rateOK 475 2459603111156889600 1548 1 1043 506818484969071829507248700533888 := Fast.rate_ok (by decide +kernel)
theorem pay476 : paidTo 476 := nextLine pay475 ⟨receipt computed_281 (by decide +kernel), receipt computed_281 (by decide +kernel), receipt computed_281 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
