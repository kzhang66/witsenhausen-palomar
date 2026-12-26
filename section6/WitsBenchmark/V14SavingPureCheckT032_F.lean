/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT029_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go29 : trialOK 55 22 11161569733475067904 655 := Fast.trial_ok (by decide +kernel)
theorem go30 : trialOK 55 22 2822086779957936640 705 := Fast.trial_ok (by decide +kernel)
theorem go31 : trialOK 55 22 104087499126013776 825 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
