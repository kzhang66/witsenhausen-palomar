/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SF
public import WitsBenchmark.V14SavingPureCheckT092_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go92 : trialOK 58 24 10099405938868031488 650 := Fast.trial_ok (by decide +kernel)
theorem go93 : trialOK 58 24 4891390428047022080 675 := Fast.trial_ok (by decide +kernel)
theorem go94 : trialOK 58 24 2369020560656247808 700 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
