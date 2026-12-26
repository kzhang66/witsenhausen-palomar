/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT018_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go18 : trialOK 54 24 34380055153422811136 625 := Fast.trial_ok (by decide +kernel)
theorem go19 : trialOK 54 24 26114131489484718080 635 := Fast.trial_ok (by decide +kernel)
theorem go20 : trialOK 54 24 19835566301641867264 645 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
