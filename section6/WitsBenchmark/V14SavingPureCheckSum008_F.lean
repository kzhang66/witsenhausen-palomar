/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum007_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_272 : rateOK 466 2225540928492413696 1642 1 834 543114996331630130641516531305155 := Fast.rate_ok (by decide +kernel)
theorem pay467 : paidTo 467 := nextLine pay466 ⟨receipt computed_272 (by decide +kernel), receipt computed_272 (by decide +kernel), receipt computed_272 (by decide +kernel)⟩
theorem computed_273 : rateOK 467 2225540928492413696 1635 1 850 536275669924997084886050227265841 := Fast.rate_ok (by decide +kernel)
theorem pay468 : paidTo 468 := nextLine pay467 ⟨receipt computed_273 (by decide +kernel), receipt computed_273 (by decide +kernel), receipt computed_273 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
