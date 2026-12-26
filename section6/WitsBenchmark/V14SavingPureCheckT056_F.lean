/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT053_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go53 : trialOK 56 23 32703320077895979008 615 := Fast.trial_ok (by decide +kernel)
theorem go54 : trialOK 56 23 21380442540361457664 630 := Fast.trial_ok (by decide +kernel)
theorem go55 : trialOK 56 23 13977887325590984704 645 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
