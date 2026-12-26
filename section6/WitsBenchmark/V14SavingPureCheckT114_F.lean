/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT111_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go111 : trialOK 62 22 51289015384148770816 575 := Fast.trial_ok (by decide +kernel)
theorem go112 : trialOK 62 22 43054924052578582528 580 := Fast.trial_ok (by decide +kernel)
theorem go113 : trialOK 62 22 26775213875526975488 595 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
