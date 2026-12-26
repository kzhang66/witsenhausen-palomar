/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BKnown
public import WitsBenchmark.V14SavingPureCheckKnown01_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem known_through2304 : ∀ i < 2304, known i = true := known_add (n:=256) known_through2048 (Fast.knowns_of (by decide +kernel))
theorem known_through2560 : ∀ i < 2560, known i = true := known_add (n:=256) known_through2304 (Fast.knowns_of (by decide +kernel))
theorem known_through2816 : ∀ i < 2816, known i = true := known_add (n:=256) known_through2560 (Fast.knowns_of (by decide +kernel))
theorem known_through3072 : ∀ i < 3072, known i = true := known_add (n:=256) known_through2816 (Fast.knowns_of (by decide +kernel))

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
