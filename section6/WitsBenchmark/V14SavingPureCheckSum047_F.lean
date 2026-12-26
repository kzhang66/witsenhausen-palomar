/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum046_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_338 : rateOK 522 5754602676005571584 1080 1 2083 389534700017781772200756256068121 := Fast.rate_ok (by decide +kernel)
theorem pay523 : paidTo 523 := nextLine pay522 ⟨receipt computed_338 (by decide +kernel), receipt computed_338 (by decide +kernel), receipt computed_338 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
