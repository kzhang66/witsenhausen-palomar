/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum083_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_407 : rateOK 574 20085536923187023872 1756 1 754 308436424926659739123835344598412 := Fast.rate_ok (by decide +kernel)
theorem pay575 : paidTo 575 := nextLine pay574 ⟨receipt computed_407 (by decide +kernel), receipt computed_407 (by decide +kernel), receipt computed_407 (by decide +kernel)⟩
theorem computed_408 : rateOK 575 20085536923187023872 1776 1 713 303165553674753067231498255455040 := Fast.rate_ok (by decide +kernel)
theorem pay576 : paidTo 576 := nextLine pay575 ⟨receipt computed_408 (by decide +kernel), receipt computed_408 (by decide +kernel), receipt computed_408 (by decide +kernel)⟩
theorem computed_409 : rateOK 576 21115344422539952128 1694 2 445 152238416969556464798600898386564 := Fast.rate_ok (by decide +kernel)
theorem pay577 : paidTo 577 := nextLine pay576 ⟨receipt computed_409 (by decide +kernel), receipt computed_409 (by decide +kernel), receipt computed_409 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
