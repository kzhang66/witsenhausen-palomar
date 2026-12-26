/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum068_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_378 : rateOK 551 11588346719223052288 1187 1 1914 346680862613292824618092855828417 := Fast.rate_ok (by decide +kernel)
theorem pay552 : paidTo 552 := nextLine pay551 ⟨receipt computed_378 (by decide +kernel), receipt computed_378 (by decide +kernel), receipt computed_378 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
