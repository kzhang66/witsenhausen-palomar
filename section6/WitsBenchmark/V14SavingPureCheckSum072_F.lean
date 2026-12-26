/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum071_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_383 : rateOK 555 13463738035001278464 1700 1 844 347759046714932889359774433546979 := Fast.rate_ok (by decide +kernel)
theorem computed_384 : rateOK 555 12182493960703105024 1571 1 1123 333578779675492945004603139705801 := Fast.rate_ok (by decide +kernel)
theorem pay556 : paidTo 556 := nextLine pay555 ⟨receipt computed_384 (by decide +kernel), receipt computed_383 (by decide +kernel), receipt computed_383 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
