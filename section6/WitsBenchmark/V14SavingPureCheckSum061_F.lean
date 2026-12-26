/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum060_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_361 : rateOK 540 9487735836358256640 1676 1 874 373503553035905602897951766056952 := Fast.rate_ok (by decide +kernel)
theorem computed_362 : rateOK 540 8584858397177636864 1449 1 1355 357977558483499107709485240455293 := Fast.rate_ok (by decide +kernel)
theorem pay541 : paidTo 541 := nextLine pay540 ⟨receipt computed_362 (by decide +kernel), receipt computed_361 (by decide +kernel), receipt computed_361 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
