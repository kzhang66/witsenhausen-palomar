/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT008_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go08 : trialOK 54 22 21921691020137619456 635 := Fast.trial_ok (by decide +kernel)
theorem go09 : trialOK 54 22 16651105392848910336 645 := Fast.trial_ok (by decide +kernel)
theorem go10 : trialOK 54 22 8478017220981061632 670 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
