/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum013_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_284 : rateOK 478 2718281828458977792 1490 1 1165 510351452754561146262649069850173 := Fast.rate_ok (by decide +kernel)
theorem pay479 : paidTo 479 := nextLine pay478 ⟨receipt computed_284 (by decide +kernel), receipt computed_284 (by decide +kernel), receipt computed_284 (by decide +kernel)⟩
theorem pay480 : paidTo 480 := nextLine pay479 ⟨receipt computed_285 (by decide +kernel), receipt computed_285 (by decide +kernel), receipt computed_285 (by decide +kernel)⟩
theorem computed_286 : rateOK 480 2857651118063092224 989 1 2185 508570505328445818671015176125591 := Fast.rate_ok (by decide +kernel)
theorem pay481 : paidTo 481 := nextLine pay480 ⟨receipt computed_286 (by decide +kernel), receipt computed_286 (by decide +kernel), receipt computed_286 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
