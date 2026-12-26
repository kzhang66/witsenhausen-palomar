/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum072_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_385 : rateOK 556 14879731724872374272 1692 1 859 357787068977227471100171123378657 := Fast.rate_ok (by decide +kernel)
theorem computed_386 : rateOK 556 12182493960703105024 1640 1 981 328444527306087150285192916031642 := Fast.rate_ok (by decide +kernel)
theorem pay557 : paidTo 557 := nextLine pay556 ⟨receipt computed_386 (by decide +kernel), receipt computed_385 (by decide +kernel), receipt computed_385 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
