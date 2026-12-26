/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0935_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify944 : inspectAll (fun n => entryTest (944+n)) 3 = true := Fast.entries_of (g := fun n => 944+n) (by decide +kernel)

theorem throughEntry947 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 947, entryTest i = true := add_checks (p:=entryTest) (throughEntry944 seed) verify944

theorem verify947 : inspectAll (fun n => entryTest (947+n)) 3 = true := Fast.entries_of (g := fun n => 947+n) (by decide +kernel)

theorem throughEntry950 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 950, entryTest i = true := add_checks (p:=entryTest) (throughEntry947 seed) verify947

theorem verify950 : inspectAll (fun n => entryTest (950+n)) 3 = true := Fast.entries_of (g := fun n => 950+n) (by decide +kernel)

theorem throughEntry953 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 953, entryTest i = true := add_checks (p:=entryTest) (throughEntry950 seed) verify950

end Wits.Gaussian.V14.Geo.Bare
