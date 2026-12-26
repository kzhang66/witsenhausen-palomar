/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum018_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_291 : rateOK 485 2857651118063092224 1357 1 1452 475158445539059282568285065742089 := Fast.rate_ok (by decide +kernel)
theorem pay486 : paidTo 486 := nextLine pay485 ⟨receipt computed_291 (by decide +kernel), receipt computed_291 (by decide +kernel), receipt computed_291 (by decide +kernel)⟩
theorem computed_292 : rateOK 486 2857651118063092224 1039 1 2100 468715973145593421917332468299991 := Fast.rate_ok (by decide +kernel)
theorem pay487 : paidTo 487 := nextLine pay486 ⟨receipt computed_292 (by decide +kernel), receipt computed_292 (by decide +kernel), receipt computed_292 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
