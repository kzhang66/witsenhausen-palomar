/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum008_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_274 : rateOK 468 2225540928492413696 1629 1 866 529471901424244841431067147762628 := Fast.rate_ok (by decide +kernel)
theorem pay469 : paidTo 469 := nextLine pay468 ⟨receipt computed_274 (by decide +kernel), receipt computed_274 (by decide +kernel), receipt computed_274 (by decide +kernel)⟩
theorem computed_275 : rateOK 469 2225540928492413696 1623 1 880 522684016105961327050585536646544 := Fast.rate_ok (by decide +kernel)
theorem pay470 : paidTo 470 := nextLine pay469 ⟨receipt computed_275 (by decide +kernel), receipt computed_275 (by decide +kernel), receipt computed_275 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
