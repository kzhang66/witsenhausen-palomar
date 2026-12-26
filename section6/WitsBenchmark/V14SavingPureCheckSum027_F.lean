/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum026_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_304 : rateOK 495 3320116922736462336 1639 1 891 443090656848082775477885334437667 := Fast.rate_ok (by decide +kernel)
theorem computed_305 : rateOK 495 3857425530696873472 1570 1 1025 475489160647680929213494874678656 := Fast.rate_ok (by decide +kernel)
theorem pay496 : paidTo 496 := nextLine pay495 ⟨receipt computed_304 (by decide +kernel), receipt computed_304 (by decide +kernel), receipt computed_305 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
