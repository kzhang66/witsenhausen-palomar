/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum042_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_332 : rateOK 516 5754602676005571584 1462 1 1284 424569458490919498186266650361735 := Fast.rate_ok (by decide +kernel)
theorem pay517 : paidTo 517 := nextLine pay516 ⟨receipt computed_332 (by decide +kernel), receipt computed_332 (by decide +kernel), receipt computed_332 (by decide +kernel)⟩
theorem computed_333 : rateOK 517 5754602676005571584 1044 1 2143 418556110283909441297458604693322 := Fast.rate_ok (by decide +kernel)
theorem pay518 : paidTo 518 := nextLine pay517 ⟨receipt computed_333 (by decide +kernel), receipt computed_333 (by decide +kernel), receipt computed_333 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
