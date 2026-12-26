/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT035_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go35 : trialOK 55 23 24227215390493036544 630 := Fast.trial_ok (by decide +kernel)
theorem go36 : trialOK 55 23 18402317433984514048 640 := Fast.trial_ok (by decide +kernel)
theorem go37 : trialOK 55 23 13977887325590984704 650 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
