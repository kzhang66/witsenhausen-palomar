/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BKnown
public import WitsBenchmark.V14SavingPureCheckKnown06_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem known_through7424 : ∀ i < 7424, known i = true := known_add (n:=256) known_through7168 (Fast.knowns_of (by decide +kernel))
theorem known_through7680 : ∀ i < 7680, known i = true := known_add (n:=256) known_through7424 (Fast.knowns_of (by decide +kernel))
theorem known_through7936 : ∀ i < 7936, known i = true := known_add (n:=256) known_through7680 (Fast.knowns_of (by decide +kernel))
theorem known_through8192 : ∀ i < 8192, known i = true := known_add (n:=256) known_through7936 (Fast.knowns_of (by decide +kernel))

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
