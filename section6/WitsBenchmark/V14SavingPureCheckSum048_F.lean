/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum047_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_339 : rateOK 523 5754602676005571584 1146 1 1951 383949006874919283627599428553099 := Fast.rate_ok (by decide +kernel)
theorem pay524 : paidTo 524 := nextLine pay523 ⟨receipt computed_339 (by decide +kernel), receipt computed_339 (by decide +kernel), receipt computed_339 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
