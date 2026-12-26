/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum080_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_401 : rateOK 568 16444646771096537088 1478 1 1340 311718638749892864345504257963709 := Fast.rate_ok (by decide +kernel)
theorem pay569 : paidTo 569 := nextLine pay568 ⟨receipt computed_401 (by decide +kernel), receipt computed_401 (by decide +kernel), receipt computed_401 (by decide +kernel)⟩
theorem computed_402 : rateOK 569 17287781840567109632 1598 1 1087 313599758273005538800727442537314 := Fast.rate_ok (by decide +kernel)
theorem pay570 : paidTo 570 := nextLine pay569 ⟨receipt computed_402 (by decide +kernel), receipt computed_402 (by decide +kernel), receipt computed_402 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
