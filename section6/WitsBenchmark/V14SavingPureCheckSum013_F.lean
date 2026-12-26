/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum012_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_282 : rateOK 476 2585709659315782656 1502 1 1137 512121626090526733474199998421311 := Fast.rate_ok (by decide +kernel)
theorem pay477 : paidTo 477 := nextLine pay476 ⟨receipt computed_282 (by decide +kernel), receipt computed_282 (by decide +kernel), receipt computed_282 (by decide +kernel)⟩
theorem computed_283 : rateOK 477 2585709659315782656 1477 1 1192 505327568648123426241127754647442 := Fast.rate_ok (by decide +kernel)
theorem pay478 : paidTo 478 := nextLine pay477 ⟨receipt computed_283 (by decide +kernel), receipt computed_283 (by decide +kernel), receipt computed_283 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
