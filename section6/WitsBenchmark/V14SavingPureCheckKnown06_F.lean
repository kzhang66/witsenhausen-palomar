/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BKnown
public import WitsBenchmark.V14SavingPureCheckKnown05_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem known_through6400 : ∀ i < 6400, known i = true := known_add (n:=256) known_through6144 (Fast.knowns_of (by decide +kernel))
theorem known_through6656 : ∀ i < 6656, known i = true := known_add (n:=256) known_through6400 (Fast.knowns_of (by decide +kernel))
theorem known_through6912 : ∀ i < 6912, known i = true := known_add (n:=256) known_through6656 (Fast.knowns_of (by decide +kernel))
theorem known_through7168 : ∀ i < 7168, known i = true := known_add (n:=256) known_through6912 (Fast.knowns_of (by decide +kernel))

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
