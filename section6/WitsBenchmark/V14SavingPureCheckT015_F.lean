/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT012_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go12 : trialOK 54 23 41991894190096736256 615 := Fast.trial_ok (by decide +kernel)
theorem go13 : trialOK 54 23 36142758274618159104 620 := Fast.trial_ok (by decide +kernel)
theorem go14 : trialOK 54 23 27453031641859588096 630 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
