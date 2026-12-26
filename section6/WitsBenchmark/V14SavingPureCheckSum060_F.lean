/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum059_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_359 : rateOK 539 9025013499433857024 1657 1 914 370996856986722574984165906010647 := Fast.rate_ok (by decide +kernel)
theorem computed_360 : rateOK 539 8166169912567415808 1490 1 1270 355343321384652030662918265798628 := Fast.rate_ok (by decide +kernel)
theorem pay540 : paidTo 540 := nextLine pay539 ⟨receipt computed_360 (by decide +kernel), receipt computed_359 (by decide +kernel), receipt computed_359 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
