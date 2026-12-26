/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT057_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go57 : trialOK 56 24 56683128219292205056 600 := Fast.trial_ok (by decide +kernel)
theorem go58 : trialOK 56 24 48787620587079729152 605 := Fast.trial_ok (by decide +kernel)
theorem go59 : trialOK 56 24 41991894190096736256 610 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
