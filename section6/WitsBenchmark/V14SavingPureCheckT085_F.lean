/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT082_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go82 : trialOK 58 23 22476641270411059200 620 := Fast.trial_ok (by decide +kernel)
theorem go83 : trialOK 58 23 19345824424687734784 625 := Fast.trial_ok (by decide +kernel)
theorem go84 : trialOK 58 23 16651105392848910336 630 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
