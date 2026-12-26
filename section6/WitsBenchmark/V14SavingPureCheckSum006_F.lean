/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum005_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_264 : rateOK 458 2013752707470428672 1664 2 388 285319801415143319824557999140082 := Fast.rate_ok (by decide +kernel)
theorem pay459 : paidTo 459 := nextLine pay458 ⟨receipt computed_264 (by decide +kernel), receipt computed_264 (by decide +kernel), receipt computed_264 (by decide +kernel)⟩
theorem computed_265 : rateOK 459 2013752707470428672 1652 2 401 282021361760271259200571273850447 := Fast.rate_ok (by decide +kernel)
theorem pay460 : paidTo 460 := nextLine pay459 ⟨receipt computed_265 (by decide +kernel), receipt computed_265 (by decide +kernel), receipt computed_265 (by decide +kernel)⟩
theorem computed_266 : rateOK 460 2013752707470428672 1638 2 416 278720981599938645224482692713830 := Fast.rate_ok (by decide +kernel)
theorem pay461 : paidTo 461 := nextLine pay460 ⟨receipt computed_266 (by decide +kernel), receipt computed_266 (by decide +kernel), receipt computed_266 (by decide +kernel)⟩
theorem computed_267 : rateOK 461 2117000016612623616 1622 2 433 282025653271838591932133724418820 := Fast.rate_ok (by decide +kernel)
theorem pay462 : paidTo 462 := nextLine pay461 ⟨receipt computed_267 (by decide +kernel), receipt computed_267 (by decide +kernel), receipt computed_267 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
