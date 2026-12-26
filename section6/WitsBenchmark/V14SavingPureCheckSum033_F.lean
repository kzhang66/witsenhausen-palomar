/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum032_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_314 : rateOK 503 4055199966844568064 1373 1 1450 435433111183076388955317332889388 := Fast.rate_ok (by decide +kernel)
theorem pay504 : paidTo 504 := nextLine pay503 ⟨receipt computed_314 (by decide +kernel), receipt computed_314 (by decide +kernel), receipt computed_314 (by decide +kernel)⟩
theorem computed_315 : rateOK 504 4055199966844568064 1025 1 2162 429364604526877840659659787720439 := Fast.rate_ok (by decide +kernel)
theorem pay505 : paidTo 505 := nextLine pay504 ⟨receipt computed_315 (by decide +kernel), receipt computed_315 (by decide +kernel), receipt computed_315 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
