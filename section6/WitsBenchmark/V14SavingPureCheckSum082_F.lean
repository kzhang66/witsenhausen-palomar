/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum081_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_403 : rateOK 570 17287781840567109632 1654 1 971 308701881447754962171580416577828 := Fast.rate_ok (by decide +kernel)
theorem pay571 : paidTo 571 := nextLine pay570 ⟨receipt computed_403 (by decide +kernel), receipt computed_403 (by decide +kernel), receipt computed_403 (by decide +kernel)⟩
theorem computed_404 : rateOK 571 18174145369442484224 1692 1 890 310394937137152754614198933880045 := Fast.rate_ok (by decide +kernel)
theorem pay572 : paidTo 572 := nextLine pay571 ⟨receipt computed_404 (by decide +kernel), receipt computed_404 (by decide +kernel), receipt computed_404 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
