/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum010_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_278 : rateOK 472 2339646851925934080 1575 1 984 515076736472754823934418059477718 := Fast.rate_ok (by decide +kernel)
theorem pay473 : paidTo 473 := nextLine pay472 ⟨receipt computed_278 (by decide +kernel), receipt computed_278 (by decide +kernel), receipt computed_278 (by decide +kernel)⟩
theorem computed_279 : rateOK 473 2339646851925934080 1585 1 966 508142058966597531877604639823929 := Fast.rate_ok (by decide +kernel)
theorem pay474 : paidTo 474 := nextLine pay473 ⟨receipt computed_279 (by decide +kernel), receipt computed_279 (by decide +kernel), receipt computed_279 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
