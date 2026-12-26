/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT047_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go47 : trialOK 56 22 26114131489484718080 620 := Fast.trial_ok (by decide +kernel)
theorem go48 : trialOK 56 22 22476641270411059200 625 := Fast.trial_ok (by decide +kernel)
theorem go49 : trialOK 56 22 14694548933794314240 640 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
