/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0899_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify908 : inspectAll (fun n => entryTest (908+n)) 3 = true := Fast.entries_of (g := fun n => 908+n) (by decide +kernel)

theorem throughEntry911 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 911, entryTest i = true := add_checks (p:=entryTest) (throughEntry908 seed) verify908

theorem verify911 : inspectAll (fun n => entryTest (911+n)) 3 = true := Fast.entries_of (g := fun n => 911+n) (by decide +kernel)

theorem throughEntry914 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 914, entryTest i = true := add_checks (p:=entryTest) (throughEntry911 seed) verify911

theorem verify914 : inspectAll (fun n => entryTest (914+n)) 3 = true := Fast.entries_of (g := fun n => 914+n) (by decide +kernel)

theorem throughEntry917 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 917, entryTest i = true := add_checks (p:=entryTest) (throughEntry914 seed) verify914

end Wits.Gaussian.V14.Geo.Bare
