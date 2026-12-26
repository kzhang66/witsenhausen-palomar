/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BRate
public import WitsBenchmark.V14SavingPureCheckSum022_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem computed_296 : rateOK 490 3158192909689687040 1620 1 920 464074843468096377360810872905101 := Fast.rate_ok (by decide +kernel)
theorem computed_297 : rateOK 490 2857651118063092224 1065 1 2058 443688872427249210156556589420753 := Fast.rate_ok (by decide +kernel)
theorem pay491 : paidTo 491 := nextLine pay490 ⟨receipt computed_297 (by decide +kernel), receipt computed_296 (by decide +kernel), receipt computed_296 (by decide +kernel)⟩

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
