/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT032_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go32 : trialOK 55 23 50022685082328965120 605 := Fast.trial_ok (by decide +kernel)
theorem go33 : trialOK 55 23 43054924052578582528 610 := Fast.trial_ok (by decide +kernel)
theorem go34 : trialOK 55 23 37057716556412862464 615 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
