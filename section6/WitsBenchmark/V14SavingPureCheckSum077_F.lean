/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum076_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_393 : rateOK 560 15642631884187672576 1449 1 1381 344702798449558968173860416056420 := Fast.rate_ok (by decide +kernel)
theorem pay561 : paidTo 561 := nextLine pay560 ⟨receipt computed_393 (by decide +kernel), receipt computed_393 (by decide +kernel), receipt computed_393 (by decide +kernel)⟩
theorem computed_394 : rateOK 561 16444646771096537088 1155 1 1992 346895560918705618824845126366160 := Fast.rate_ok (by decide +kernel)
theorem pay562 : paidTo 562 := nextLine pay561 ⟨receipt computed_394 (by decide +kernel), receipt computed_394 (by decide +kernel), receipt computed_394 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
