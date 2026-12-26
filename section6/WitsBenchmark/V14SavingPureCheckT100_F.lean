/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT097_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go97 : trialOK 60 22 53918659434933338112 580 := Fast.trial_ok (by decide +kernel)
theorem go98 : trialOK 60 22 28860578672974147584 600 := Fast.trial_ok (by decide +kernel)
theorem go99 : trialOK 60 22 4106112036146022400 665 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
