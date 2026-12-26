/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BKnown
public import WitsBenchmark.V14SavingPureCheckKnown00_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem known_through1280 : ∀ i < 1280, known i = true := known_add (n:=256) known_through1024 (Fast.knowns_of (by decide +kernel))
theorem known_through1536 : ∀ i < 1536, known i = true := known_add (n:=256) known_through1280 (Fast.knowns_of (by decide +kernel))
theorem known_through1792 : ∀ i < 1792, known i = true := known_add (n:=256) known_through1536 (Fast.knowns_of (by decide +kernel))
theorem known_through2048 : ∀ i < 2048, known i = true := known_add (n:=256) known_through1792 (Fast.knowns_of (by decide +kernel))

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
