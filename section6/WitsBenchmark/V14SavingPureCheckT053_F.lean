/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT050_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go50 : trialOK 56 23 51289015384148770816 600 := Fast.trial_ok (by decide +kernel)
theorem go51 : trialOK 56 23 44144864644128595968 605 := Fast.trial_ok (by decide +kernel)
theorem go52 : trialOK 56 23 37995837117410041856 610 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
