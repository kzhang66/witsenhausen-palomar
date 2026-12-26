/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT060_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go60 : trialOK 56 24 36142758274618159104 615 := Fast.trial_ok (by decide +kernel)
theorem go61 : trialOK 56 24 31108360336966164480 620 := Fast.trial_ok (by decide +kernel)
theorem go62 : trialOK 56 24 26775213875526975488 625 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
