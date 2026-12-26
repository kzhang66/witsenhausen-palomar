/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum017_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_290 : rateOK 484 2857651118063092224 1023 1 2127 481686280416342808516760874484052 := Fast.rate_ok (by decide +kernel)
theorem pay485 : paidTo 485 := nextLine pay484 ⟨receipt computed_290 (by decide +kernel), receipt computed_290 (by decide +kernel), receipt computed_290 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
