/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum009_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_276 : rateOK 470 2225540928492413696 1618 1 893 515937303828960015179584687782609 := Fast.rate_ok (by decide +kernel)
theorem pay471 : paidTo 471 := nextLine pay470 ⟨receipt computed_276 (by decide +kernel), receipt computed_276 (by decide +kernel), receipt computed_276 (by decide +kernel)⟩
theorem computed_277 : rateOK 471 2225540928492413696 1612 1 908 509267576972598132195415244934217 := Fast.rate_ok (by decide +kernel)
theorem pay472 : paidTo 472 := nextLine pay471 ⟨receipt computed_277 (by decide +kernel), receipt computed_277 (by decide +kernel), receipt computed_277 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
