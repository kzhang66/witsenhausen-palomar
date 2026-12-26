/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT072_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go72 : trialOK 58 22 23629043311192395776 615 := Fast.trial_ok (by decide +kernel)
theorem go73 : trialOK 58 22 20337706053236371456 620 := Fast.trial_ok (by decide +kernel)
theorem go74 : trialOK 58 22 17504825822210015232 625 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
