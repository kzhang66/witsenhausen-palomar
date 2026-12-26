/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum014_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_287 : rateOK 481 2857651118063092224 1014 1 2138 501729589208161612070567070435449 := Fast.rate_ok (by decide +kernel)
theorem pay482 : paidTo 482 := nextLine pay481 ⟨receipt computed_287 (by decide +kernel), receipt computed_287 (by decide +kernel), receipt computed_287 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
