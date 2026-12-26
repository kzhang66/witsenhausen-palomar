/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0962_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify971 : inspectAll (fun n => entryTest (971+n)) 3 = true := Fast.entries_of (g := fun n => 971+n) (by decide +kernel)

theorem throughEntry974 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 974, entryTest i = true := add_checks (p:=entryTest) (throughEntry971 seed) verify971

theorem verify974 : inspectAll (fun n => entryTest (974+n)) 3 = true := Fast.entries_of (g := fun n => 974+n) (by decide +kernel)

theorem throughEntry977 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 977, entryTest i = true := add_checks (p:=entryTest) (throughEntry974 seed) verify974

theorem verify977 : inspectAll (fun n => entryTest (977+n)) 3 = true := Fast.entries_of (g := fun n => 977+n) (by decide +kernel)

theorem throughEntry980 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 980, entryTest i = true := add_checks (p:=entryTest) (throughEntry977 seed) verify977

end Wits.Gaussian.V14.Geo.Bare
