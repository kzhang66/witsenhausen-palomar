/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum061_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_363 : rateOK 541 9974182454814427136 1687 1 851 376049451692543898712168551451411 := Fast.rate_ok (by decide +kernel)
theorem computed_364 : rateOK 541 8584858397177636864 1601 1 1040 352600958644369301861809631636636 := Fast.rate_ok (by decide +kernel)
theorem pay542 : paidTo 542 := nextLine pay541 ⟨receipt computed_364 (by decide +kernel), receipt computed_363 (by decide +kernel), receipt computed_363 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
