/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT089_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go89 : trialOK 58 24 32703320077895979008 610 := Fast.trial_ok (by decide +kernel)
theorem go90 : trialOK 58 24 28148008446635126784 615 := Fast.trial_ok (by decide +kernel)
theorem go91 : trialOK 58 24 24227215390493036544 620 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
