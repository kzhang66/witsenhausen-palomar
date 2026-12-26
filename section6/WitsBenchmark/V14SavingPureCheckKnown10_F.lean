/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BKnown
public import WitsBenchmark.V14SavingPureCheckKnown09_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem known_through10496 : ∀ i < 10496, known i = true := known_add (n:=256) known_through10240 (Fast.knowns_of (by decide +kernel))
theorem known_through10752 : ∀ i < 10752, known i = true := known_add (n:=256) known_through10496 (Fast.knowns_of (by decide +kernel))
theorem known_through11008 : ∀ i < 11008, known i = true := known_add (n:=256) known_through10752 (Fast.knowns_of (by decide +kernel))
theorem known_through11264 : ∀ i < 11264, known i = true := known_add (n:=256) known_through11008 (Fast.knowns_of (by decide +kernel))

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
