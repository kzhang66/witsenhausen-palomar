/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT100_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go100 : trialOK 60 23 51289015384148770816 585 := Fast.trial_ok (by decide +kernel)
theorem go101 : trialOK 60 23 37057716556412862464 595 := Fast.trial_ok (by decide +kernel)
theorem go102 : trialOK 60 23 58570542540153120 810 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
