/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum043_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_334 : rateOK 518 5754602676005571584 1105 1 2021 412603498804120349069283745494796 := Fast.rate_ok (by decide +kernel)
theorem pay519 : paidTo 519 := nextLine pay518 ⟨receipt computed_334 (by decide +kernel), receipt computed_334 (by decide +kernel), receipt computed_334 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
