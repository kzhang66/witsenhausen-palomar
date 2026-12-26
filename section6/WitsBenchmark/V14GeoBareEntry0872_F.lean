/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0863_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify872 : inspectAll (fun n => entryTest (872+n)) 3 = true := Fast.entries_of (g := fun n => 872+n) (by decide +kernel)

theorem throughEntry875 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 875, entryTest i = true := add_checks (p:=entryTest) (throughEntry872 seed) verify872

theorem verify875 : inspectAll (fun n => entryTest (875+n)) 3 = true := Fast.entries_of (g := fun n => 875+n) (by decide +kernel)

theorem throughEntry878 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 878, entryTest i = true := add_checks (p:=entryTest) (throughEntry875 seed) verify875

theorem verify878 : inspectAll (fun n => entryTest (878+n)) 3 = true := Fast.entries_of (g := fun n => 878+n) (by decide +kernel)

theorem throughEntry881 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 881, entryTest i = true := add_checks (p:=entryTest) (throughEntry878 seed) verify878

end Wits.Gaussian.V14.Geo.Bare
