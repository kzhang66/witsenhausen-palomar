/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT066_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go66 : trialOK 58 22 58118068441884729344 585 := Fast.trial_ok (by decide +kernel)
theorem go67 : trialOK 58 22 50022685082328965120 590 := Fast.trial_ok (by decide +kernel)
theorem go68 : trialOK 58 22 43054924052578582528 595 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
