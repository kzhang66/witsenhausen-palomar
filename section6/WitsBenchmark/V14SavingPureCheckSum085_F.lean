/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum084_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_410 : rateOK 577 21115344422539952128 1750 2 386 149561689844594154852106014265023 := Fast.rate_ok (by decide +kernel)
theorem pay578 : paidTo 578 := nextLine pay577 ⟨receipt computed_410 (by decide +kernel), receipt computed_410 (by decide +kernel), receipt computed_410 (by decide +kernel)⟩
theorem computed_411 : rateOK 578 21115344422539952128 1774 2 362 146990807352123317889605025351285 := Fast.rate_ok (by decide +kernel)
theorem pay579 : paidTo 579 := nextLine pay578 ⟨receipt computed_411 (by decide +kernel), receipt computed_411 (by decide +kernel), receipt computed_411 (by decide +kernel)⟩
theorem computed_412 : rateOK 579 21115344422539952128 1794 2 341 144387859183929548436920460367799 := Fast.rate_ok (by decide +kernel)
theorem pay580 : paidTo 580 := nextLine pay579 ⟨receipt computed_412 (by decide +kernel), receipt computed_412 (by decide +kernel), receipt computed_412 (by decide +kernel)⟩
theorem computed_413 : rateOK 580 21115344422539952128 1808 2 328 141888677115716427419525053719046 := Fast.rate_ok (by decide +kernel)
theorem pay581 : paidTo 581 := nextLine pay580 ⟨receipt computed_413 (by decide +kernel), receipt computed_413 (by decide +kernel), receipt computed_413 (by decide +kernel)⟩
theorem computed_414 : rateOK 581 21115344422539952128 1822 2 315 139366844257289054575189881181511 := Fast.rate_ok (by decide +kernel)
theorem pay582 : paidTo 582 := nextLine pay581 ⟨receipt computed_414 (by decide +kernel), receipt computed_414 (by decide +kernel), receipt computed_414 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
