/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum063_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_368 : rateOK 544 9487735836358256640 1691 1 853 351889308392727447407754724738020 := Fast.rate_ok (by decide +kernel)
theorem computed_369 : rateOK 544 11023176380641271808 1617 1 1002 376382952044237892018034746075741 := Fast.rate_ok (by decide +kernel)
theorem pay545 : paidTo 545 := nextLine pay544 ⟨receipt computed_368 (by decide +kernel), receipt computed_368 (by decide +kernel), receipt computed_369 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
