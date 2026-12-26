/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BKnown
public import WitsBenchmark.V14SavingPureCheckKnown07_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem known_through8448 : ∀ i < 8448, known i = true := known_add (n:=256) known_through8192 (Fast.knowns_of (by decide +kernel))
theorem known_through8704 : ∀ i < 8704, known i = true := known_add (n:=256) known_through8448 (Fast.knowns_of (by decide +kernel))
theorem known_through8960 : ∀ i < 8960, known i = true := known_add (n:=256) known_through8704 (Fast.knowns_of (by decide +kernel))
theorem known_through9216 : ∀ i < 9216, known i = true := known_add (n:=256) known_through8960 (Fast.knowns_of (by decide +kernel))

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
