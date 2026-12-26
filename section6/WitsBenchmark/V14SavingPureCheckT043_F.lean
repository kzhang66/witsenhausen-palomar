/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT040_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go40 : trialOK 55 24 30340292183584948224 625 := Fast.trial_ok (by decide +kernel)
theorem go41 : trialOK 55 24 7671227212295400448 675 := Fast.trial_ok (by decide +kernel)
theorem go42 : trialOK 55 24 4425913085519239168 695 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
