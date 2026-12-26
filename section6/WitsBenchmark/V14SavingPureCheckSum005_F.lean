/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum004_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_258 : rateOK 452 1915540829013850624 1654 4 195 149040452559092255153395722488774 := Fast.rate_ok (by decide +kernel)
theorem pay453 : paidTo 453 := nextLine pay452 ⟨receipt computed_258 (by decide +kernel), receipt computed_258 (by decide +kernel), receipt computed_258 (by decide +kernel)⟩
theorem computed_259 : rateOK 453 1915540829013850624 1638 4 204 147403459195427547634756077203533 := Fast.rate_ok (by decide +kernel)
theorem pay454 : paidTo 454 := nextLine pay453 ⟨receipt computed_259 (by decide +kernel), receipt computed_259 (by decide +kernel), receipt computed_259 (by decide +kernel)⟩
theorem computed_260 : rateOK 454 1915540829013850624 1618 4 216 145766657302351926861919280462220 := Fast.rate_ok (by decide +kernel)
theorem pay455 : paidTo 455 := nextLine pay454 ⟨receipt computed_260 (by decide +kernel), receipt computed_260 (by decide +kernel), receipt computed_260 (by decide +kernel)⟩
theorem computed_261 : rateOK 455 1915540829013850624 1578 4 236 144142543821796790840998076869543 := Fast.rate_ok (by decide +kernel)
theorem pay456 : paidTo 456 := nextLine pay455 ⟨receipt computed_261 (by decide +kernel), receipt computed_261 (by decide +kernel), receipt computed_261 (by decide +kernel)⟩
theorem computed_262 : rateOK 456 1915540829013850624 1298 4 378 142528923224821098008461025397425 := Fast.rate_ok (by decide +kernel)
theorem pay457 : paidTo 457 := nextLine pay456 ⟨receipt computed_262 (by decide +kernel), receipt computed_262 (by decide +kernel), receipt computed_262 (by decide +kernel)⟩
theorem computed_263 : rateOK 457 2013752707470428672 1672 2 377 288637731666624616235594428773668 := Fast.rate_ok (by decide +kernel)
theorem pay458 : paidTo 458 := nextLine pay457 ⟨receipt computed_263 (by decide +kernel), receipt computed_263 (by decide +kernel), receipt computed_263 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
