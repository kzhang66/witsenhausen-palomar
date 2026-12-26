/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum024_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_300 : rateOK 492 3490342957461751296 1632 1 895 472663902420629282561323162128455 := Fast.rate_ok (by decide +kernel)
theorem computed_301 : rateOK 492 3004166023946357248 1567 1 1038 441570587035935940581234195535361 := Fast.rate_ok (by decide +kernel)
theorem pay493 : paidTo 493 := nextLine pay492 ⟨receipt computed_301 (by decide +kernel), receipt computed_300 (by decide +kernel), receipt computed_300 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
