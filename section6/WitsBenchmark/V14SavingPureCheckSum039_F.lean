/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum038_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_325 : rateOK 511 5206979827179707392 1626 1 934 435285798496412773627735616308385 := Fast.rate_ok (by decide +kernel)
theorem computed_326 : rateOK 511 4481689070337945600 1628 1 940 406658529364489869170780434033470 := Fast.rate_ok (by decide +kernel)
theorem pay512 : paidTo 512 := nextLine pay511 ⟨receipt computed_326 (by decide +kernel), receipt computed_325 (by decide +kernel), receipt computed_325 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
