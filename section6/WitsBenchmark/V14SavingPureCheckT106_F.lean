/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT103_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go103 : trialOK 60 24 47583049942856073216 590 := Fast.trial_ok (by decide +kernel)
theorem go104 : trialOK 60 24 35250390393271361536 600 := Fast.trial_ok (by decide +kernel)
theorem go105 : trialOK 60 24 30340292183584948224 605 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
