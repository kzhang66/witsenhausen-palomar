/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum025_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_302 : rateOK 493 3320116922736462336 1534 1 1103 456329848034988957771336169305039 := Fast.rate_ok (by decide +kernel)
theorem pay494 : paidTo 494 := nextLine pay493 ⟨receipt computed_302 (by decide +kernel), receipt computed_302 (by decide +kernel), receipt computed_302 (by decide +kernel)⟩
theorem computed_303 : rateOK 494 3490342957461751296 1515 1 1142 460627718476964254809230202359651 := Fast.rate_ok (by decide +kernel)
theorem pay495 : paidTo 495 := nextLine pay494 ⟨receipt computed_303 (by decide +kernel), receipt computed_303 (by decide +kernel), receipt computed_303 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
