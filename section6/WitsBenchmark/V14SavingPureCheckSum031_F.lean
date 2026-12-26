/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum030_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_312 : rateOK 501 4055199966844568064 1066 1 2071 447805963020176387787110249368018 := Fast.rate_ok (by decide +kernel)
theorem pay502 : paidTo 502 := nextLine pay501 ⟨receipt computed_312 (by decide +kernel), receipt computed_312 (by decide +kernel), receipt computed_312 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
