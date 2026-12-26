/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BKnown
public import WitsBenchmark.V14SavingPureCheckKnown04_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem known_through5376 : ∀ i < 5376, known i = true := known_add (n:=256) known_through5120 (Fast.knowns_of (by decide +kernel))
theorem known_through5632 : ∀ i < 5632, known i = true := known_add (n:=256) known_through5376 (Fast.knowns_of (by decide +kernel))
theorem known_through5888 : ∀ i < 5888, known i = true := known_add (n:=256) known_through5632 (Fast.knowns_of (by decide +kernel))
theorem known_through6144 : ∀ i < 6144, known i = true := known_add (n:=256) known_through5888 (Fast.knowns_of (by decide +kernel))

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
