/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum016_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_289 : rateOK 483 2857651118063092224 949 1 2275 488288244738868589429251316228837 := Fast.rate_ok (by decide +kernel)
theorem pay484 : paidTo 484 := nextLine pay483 ⟨receipt computed_289 (by decide +kernel), receipt computed_289 (by decide +kernel), receipt computed_289 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
