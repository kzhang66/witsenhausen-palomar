/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum067_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_376 : rateOK 549 11588346719223052288 1539 1 1176 357201830866675863386956763690570 := Fast.rate_ok (by decide +kernel)
theorem pay550 : paidTo 550 := nextLine pay549 ⟨receipt computed_376 (by decide +kernel), receipt computed_376 (by decide +kernel), receipt computed_376 (by decide +kernel)⟩
theorem computed_377 : rateOK 550 11588346719223052288 1142 1 2003 351919882706853488601331856748575 := Fast.rate_ok (by decide +kernel)
theorem pay551 : paidTo 551 := nextLine pay550 ⟨receipt computed_377 (by decide +kernel), receipt computed_377 (by decide +kernel), receipt computed_377 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
