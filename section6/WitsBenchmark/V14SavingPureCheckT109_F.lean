/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT106_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go106 : trialOK 60 24 13977887325590984704 630 := Fast.trial_ok (by decide +kernel)
theorem go107 : trialOK 60 24 7671227212295400448 650 := Fast.trial_ok (by decide +kernel)
theorem go108 : trialOK 60 24 3118888237495450112 680 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
