/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum041_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_331 : rateOK 515 5754602676005571584 1069 1 2087 430689364703584391228198825101967 := Fast.rate_ok (by decide +kernel)
theorem pay516 : paidTo 516 := nextLine pay515 ⟨receipt computed_331 (by decide +kernel), receipt computed_331 (by decide +kernel), receipt computed_331 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
