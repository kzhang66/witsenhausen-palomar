/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BKnown
public import WitsBenchmark.V14SavingPureCheckKnown02_F

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem known_through3328 : ∀ i < 3328, known i = true := known_add (n:=256) known_through3072 (Fast.knowns_of (by decide +kernel))
theorem known_through3584 : ∀ i < 3584, known i = true := known_add (n:=256) known_through3328 (Fast.knowns_of (by decide +kernel))
theorem known_through3840 : ∀ i < 3840, known i = true := known_add (n:=256) known_through3584 (Fast.knowns_of (by decide +kernel))
theorem known_through4096 : ∀ i < 4096, known i = true := known_add (n:=256) known_through3840 (Fast.knowns_of (by decide +kernel))

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
