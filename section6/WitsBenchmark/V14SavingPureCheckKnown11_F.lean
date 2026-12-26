/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BKnown
public import WitsBenchmark.V14SavingPureCheckKnown10_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem known_through11520 : ∀ i < 11520, known i = true := known_add (n:=256) known_through11264 (Fast.knowns_of (by decide +kernel))
theorem known_through11776 : ∀ i < 11776, known i = true := known_add (n:=256) known_through11520 (Fast.knowns_of (by decide +kernel))
theorem known_through11963 : ∀ i < 11963, known i = true := known_add (n:=187) known_through11776 (Fast.knowns_of (by decide +kernel))

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
