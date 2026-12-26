/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT005_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go05 : trialOK 54 22 44144864644128595968 610 := Fast.trial_ok (by decide +kernel)
theorem go06 : trialOK 54 22 37995837117410041856 615 := Fast.trial_ok (by decide +kernel)
theorem go07 : trialOK 54 22 28860578672974147584 625 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
