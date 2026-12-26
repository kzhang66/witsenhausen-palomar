/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum015_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_288 : rateOK 482 2857651118063092224 1022 1 2125 494969091848374738834176586545528 := Fast.rate_ok (by decide +kernel)
theorem pay483 : paidTo 483 := nextLine pay482 ⟨receipt computed_288 (by decide +kernel), receipt computed_288 (by decide +kernel), receipt computed_288 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
