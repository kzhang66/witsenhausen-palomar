/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BKnown
public import WitsBenchmark.V14SavingPureCheckKnown08_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem known_through9472 : ∀ i < 9472, known i = true := known_add (n:=256) known_through9216 (Fast.knowns_of (by decide +kernel))
theorem known_through9728 : ∀ i < 9728, known i = true := known_add (n:=256) known_through9472 (Fast.knowns_of (by decide +kernel))
theorem known_through9984 : ∀ i < 9984, known i = true := known_add (n:=256) known_through9728 (Fast.knowns_of (by decide +kernel))
theorem known_through10240 : ∀ i < 10240, known i = true := known_add (n:=256) known_through9984 (Fast.knowns_of (by decide +kernel))

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
