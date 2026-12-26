/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum082_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_405 : rateOK 572 18174145369442484224 1717 1 839 305431257209883924546798042636253 := Fast.rate_ok (by decide +kernel)
theorem pay573 : paidTo 573 := nextLine pay572 ⟨receipt computed_405 (by decide +kernel), receipt computed_405 (by decide +kernel), receipt computed_405 (by decide +kernel)⟩
theorem computed_406 : rateOK 573 19105953728231022592 1741 1 787 306924577459907126135069077652335 := Fast.rate_ok (by decide +kernel)
theorem pay574 : paidTo 574 := nextLine pay573 ⟨receipt computed_406 (by decide +kernel), receipt computed_406 (by decide +kernel), receipt computed_406 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
