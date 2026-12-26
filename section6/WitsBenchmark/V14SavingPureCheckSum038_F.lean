/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum037_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_323 : rateOK 510 5206979827179707392 1644 1 895 441260936166110142238837298314400 := Fast.rate_ok (by decide +kernel)
theorem computed_324 : rateOK 510 4263114515168705024 1596 1 1006 403369593078606490100842266641444 := Fast.rate_ok (by decide +kernel)
theorem pay511 : paidTo 511 := nextLine pay510 ⟨receipt computed_324 (by decide +kernel), receipt computed_323 (by decide +kernel), receipt computed_323 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
