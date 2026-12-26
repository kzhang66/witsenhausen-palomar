/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum064_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_370 : rateOK 545 9974182454814427136 1683 1 870 354508875391249674727903582540172 := Fast.rate_ok (by decide +kernel)
theorem computed_371 : rateOK 545 11023176380641271808 1559 1 1126 370957404887782264732396988129331 := Fast.rate_ok (by decide +kernel)
theorem pay546 : paidTo 546 := nextLine pay545 ⟨receipt computed_370 (by decide +kernel), receipt computed_370 (by decide +kernel), receipt computed_371 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
