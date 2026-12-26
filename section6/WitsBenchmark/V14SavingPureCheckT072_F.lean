/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT069_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go69 : trialOK 58 22 37057716556412862464 600 := Fast.trial_ok (by decide +kernel)
theorem go70 : trialOK 58 22 31895872228214026240 605 := Fast.trial_ok (by decide +kernel)
theorem go71 : trialOK 58 22 27453031641859588096 610 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
