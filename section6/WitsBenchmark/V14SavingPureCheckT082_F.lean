/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT079_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go79 : trialOK 58 23 35250390393271361536 605 := Fast.trial_ok (by decide +kernel)
theorem go80 : trialOK 58 23 30340292183584948224 610 := Fast.trial_ok (by decide +kernel)
theorem go81 : trialOK 58 23 26114131489484718080 615 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
