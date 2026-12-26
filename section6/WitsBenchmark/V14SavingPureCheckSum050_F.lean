/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum049_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_342 : rateOK 525 6685894442279081984 1672 1 861 398128550394148138393823333153543 := Fast.rate_ok (by decide +kernel)
theorem computed_343 : rateOK 525 6049647464412778496 1551 1 1121 381418112653994746468041377753792 := Fast.rate_ok (by decide +kernel)
theorem pay526 : paidTo 526 := nextLine pay525 ⟨receipt computed_343 (by decide +kernel), receipt computed_342 (by decide +kernel), receipt computed_342 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
