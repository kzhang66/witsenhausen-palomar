/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BKnown
public import WitsBenchmark.V14SavingPureCheck00_M

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
theorem known_through256 : ∀ i < 256, known i = true := known_add (n:=256) start_known (Fast.knowns_of (by decide +kernel))
theorem known_through512 : ∀ i < 512, known i = true := known_add (n:=256) known_through256 (Fast.knowns_of (by decide +kernel))
theorem known_through768 : ∀ i < 768, known i = true := known_add (n:=256) known_through512 (Fast.knowns_of (by decide +kernel))
theorem known_through1024 : ∀ i < 1024, known i = true := known_add (n:=256) known_through768 (Fast.knowns_of (by decide +kernel))

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
