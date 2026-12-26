/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT015_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go15 : trialOK 54 23 20852557533163589632 640 := Fast.trial_ok (by decide +kernel)
theorem go16 : trialOK 54 23 2752409209097459200 715 := Fast.trial_ok (by decide +kernel)
theorem go17 : trialOK 54 23 363301069534347584 790 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
