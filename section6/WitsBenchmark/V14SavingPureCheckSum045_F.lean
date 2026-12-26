/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum044_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_335 : rateOK 519 5754602676005571584 1425 1 1368 406720275415336781832944368769106 := Fast.rate_ok (by decide +kernel)
theorem pay520 : paidTo 520 := nextLine pay519 ⟨receipt computed_335 (by decide +kernel), receipt computed_335 (by decide +kernel), receipt computed_335 (by decide +kernel)⟩
theorem computed_336 : rateOK 520 5754602676005571584 1080 1 2077 400922340725664902936338039182825 := Fast.rate_ok (by decide +kernel)
theorem pay521 : paidTo 521 := nextLine pay520 ⟨receipt computed_336 (by decide +kernel), receipt computed_336 (by decide +kernel), receipt computed_336 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
