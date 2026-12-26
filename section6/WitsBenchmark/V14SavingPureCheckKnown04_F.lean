/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BKnown
public import WitsBenchmark.V14SavingPureCheckKnown03_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem known_through4352 : ∀ i < 4352, known i = true := known_add (n:=256) known_through4096 (Fast.knowns_of (by decide +kernel))
theorem known_through4608 : ∀ i < 4608, known i = true := known_add (n:=256) known_through4352 (Fast.knowns_of (by decide +kernel))
theorem known_through4864 : ∀ i < 4864, known i = true := known_add (n:=256) known_through4608 (Fast.knowns_of (by decide +kernel))
theorem known_through5120 : ∀ i < 5120, known i = true := known_add (n:=256) known_through4864 (Fast.knowns_of (by decide +kernel))

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
