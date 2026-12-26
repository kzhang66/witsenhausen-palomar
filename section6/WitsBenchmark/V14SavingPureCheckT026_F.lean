/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT023_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go23 : trialOK 55 22 52587402990182850560 600 := Fast.trial_ok (by decide +kernel)
theorem go24 : trialOK 55 22 45262397213133307904 605 := Fast.trial_ok (by decide +kernel)
theorem go25 : trialOK 55 22 38957706313461530624 610 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
