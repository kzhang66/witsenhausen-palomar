/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT0_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go01 : trialOK 53 22 32703320077895979008 625 := Fast.trial_ok (by decide +kernel)
theorem go02 : trialOK 53 22 24840530268079804416 635 := Fast.trial_ok (by decide +kernel)
theorem go03 : trialOK 53 22 16651105392848910336 650 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
