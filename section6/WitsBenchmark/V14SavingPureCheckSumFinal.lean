/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheckSum087_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_441 : rateOK 608 21115344422539952128 1938 8 57 21067652159565480792840731007428 := by decide +kernel
theorem pay609 : paidTo 609 := nextLine pay608 ⟨receipt computed_441 (by decide +kernel), receipt computed_441 (by decide +kernel), Or.inl (by decide +kernel)⟩
theorem computed_442 : rateOK 609 21115344422539952128 1946 8 56 20663983444979695573170645029155 := by decide +kernel
theorem pay610 : paidTo 610 := nextLine pay609 ⟨receipt computed_442 (by decide +kernel), receipt computed_442 (by decide +kernel), Or.inl (by decide +kernel)⟩
theorem computed_443 : rateOK 610 21115344422539952128 1754 16 53 10096161426392496246470188166216 := by decide +kernel
theorem pay611 : paidTo 611 := nextLine pay610 ⟨receipt computed_443 (by decide +kernel), Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩
theorem computed_444 : rateOK 611 21115344422539952128 1818 16 45 9902837973980435661727677277014 := by decide +kernel
theorem pay612 : paidTo 612 := nextLine pay611 ⟨receipt computed_444 (by decide +kernel), Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩
theorem computed_445 : rateOK 612 21115344422539952128 1850 16 41 9709212886664842272379701184742 := by decide +kernel
theorem pay613 : paidTo 613 := nextLine pay612 ⟨receipt computed_445 (by decide +kernel), Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
