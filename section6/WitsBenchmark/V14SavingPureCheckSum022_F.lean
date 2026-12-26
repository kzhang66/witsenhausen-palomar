/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum021_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_295 : rateOK 489 2857651118063092224 1041 1 2104 449833312913924012440352526834456 := Fast.rate_ok (by decide +kernel)
theorem pay490 : paidTo 490 := nextLine pay489 ⟨receipt computed_295 (by decide +kernel), receipt computed_295 (by decide +kernel), receipt computed_295 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
