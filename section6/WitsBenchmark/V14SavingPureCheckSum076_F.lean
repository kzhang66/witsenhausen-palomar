/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum075_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_391 : rateOK 559 14154038645375379456 1706 1 841 334516950268274839866029204302792 := Fast.rate_ok (by decide +kernel)
theorem computed_392 : rateOK 559 15642631884187672576 1598 1 1064 349892563537729529994063246590823 := Fast.rate_ok (by decide +kernel)
theorem pay560 : paidTo 560 := nextLine pay559 ⟨receipt computed_391 (by decide +kernel), receipt computed_391 (by decide +kernel), receipt computed_392 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
