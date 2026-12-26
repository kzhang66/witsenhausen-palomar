/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum058_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_357 : rateOK 537 8166169912567415808 1431 1 1386 365996642295622123033860740832952 := Fast.rate_ok (by decide +kernel)
theorem pay538 : paidTo 538 := nextLine pay537 ⟨receipt computed_357 (by decide +kernel), receipt computed_357 (by decide +kernel), receipt computed_357 (by decide +kernel)⟩
theorem computed_358 : rateOK 538 8166169912567415808 1149 1 1971 360642248526457174190124056236352 := Fast.rate_ok (by decide +kernel)
theorem pay539 : paidTo 539 := nextLine pay538 ⟨receipt computed_358 (by decide +kernel), receipt computed_358 (by decide +kernel), receipt computed_358 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
