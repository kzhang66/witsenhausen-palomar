/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT076_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go76 : trialOK 58 23 55283616797068148736 590 := Fast.trial_ok (by decide +kernel)
theorem go77 : trialOK 58 23 47583049942856073216 595 := Fast.trial_ok (by decide +kernel)
theorem go78 : trialOK 58 23 40955110628455178240 600 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
