/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT086_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go86 : trialOK 58 24 51289015384148770816 595 := Fast.trial_ok (by decide +kernel)
theorem go87 : trialOK 58 24 44144864644128595968 600 := Fast.trial_ok (by decide +kernel)
theorem go88 : trialOK 58 24 37995837117410041856 605 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
