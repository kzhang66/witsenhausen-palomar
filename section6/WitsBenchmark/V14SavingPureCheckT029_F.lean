/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT026_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go26 : trialOK 55 22 25469371285705666560 625 := Fast.trial_ok (by decide +kernel)
theorem go27 : trialOK 55 22 19345824424687734784 635 := Fast.trial_ok (by decide +kernel)
theorem go28 : trialOK 55 22 14694548933794314240 645 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
