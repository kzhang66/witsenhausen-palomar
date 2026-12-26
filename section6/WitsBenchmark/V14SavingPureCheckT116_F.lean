/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT114_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go114 : trialOK 62 22 16651105392848910336 610 := Fast.trial_ok (by decide +kernel)
theorem go115 : trialOK 62 22 7671227212295400448 635 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
