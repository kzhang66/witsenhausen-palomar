/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT044_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go44 : trialOK 56 22 53918659434933338112 595 := Fast.trial_ok (by decide +kernel)
theorem go45 : trialOK 56 22 46408220253809614848 600 := Fast.trial_ok (by decide +kernel)
theorem go46 : trialOK 56 22 39943925344143081472 605 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
