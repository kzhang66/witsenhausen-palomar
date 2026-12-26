/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum039_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_327 : rateOK 512 4481689070337945600 1651 1 894 400682022977091844430695901152454 := Fast.rate_ok (by decide +kernel)
theorem computed_328 : rateOK 512 5473947391727049728 1597 1 996 439180187286670940166956950799632 := Fast.rate_ok (by decide +kernel)
theorem pay513 : paidTo 513 := nextLine pay512 ⟨receipt computed_327 (by decide +kernel), receipt computed_327 (by decide +kernel), receipt computed_328 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
