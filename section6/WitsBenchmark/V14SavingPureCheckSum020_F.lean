/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum019_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_293 : rateOK 487 2857651118063092224 1010 1 2162 462346125622889578084253543524862 := Fast.rate_ok (by decide +kernel)
theorem pay488 : paidTo 488 := nextLine pay487 ⟨receipt computed_293 (by decide +kernel), receipt computed_293 (by decide +kernel), receipt computed_293 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
