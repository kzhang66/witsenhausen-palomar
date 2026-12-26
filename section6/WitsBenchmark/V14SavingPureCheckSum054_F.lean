/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum053_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_350 : rateOK 530 7767901106306556928 1533 1 1158 396599850577593466463376551301556 := Fast.rate_ok (by decide +kernel)
theorem pay531 : paidTo 531 := nextLine pay530 ⟨receipt computed_350 (by decide +kernel), receipt computed_350 (by decide +kernel), receipt computed_350 (by decide +kernel)⟩
theorem computed_351 : rateOK 531 8166169912567415808 1089 1 2075 399657055616484792312507163048233 := Fast.rate_ok (by decide +kernel)
theorem pay532 : paidTo 532 := nextLine pay531 ⟨receipt computed_351 (by decide +kernel), receipt computed_351 (by decide +kernel), receipt computed_351 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
