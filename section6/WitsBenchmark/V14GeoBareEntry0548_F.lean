/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0539_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify548 : inspectAll (fun n => entryTest (548+n)) 3 = true := Fast.entries_of (g := fun n => 548+n) (by decide +kernel)

theorem throughEntry551 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 551, entryTest i = true := add_checks (p:=entryTest) (throughEntry548 seed) verify548

theorem verify551 : inspectAll (fun n => entryTest (551+n)) 3 = true := Fast.entries_of (g := fun n => 551+n) (by decide +kernel)

theorem throughEntry554 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 554, entryTest i = true := add_checks (p:=entryTest) (throughEntry551 seed) verify551

theorem verify554 : inspectAll (fun n => entryTest (554+n)) 3 = true := Fast.entries_of (g := fun n => 554+n) (by decide +kernel)

theorem throughEntry557 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 557, entryTest i = true := add_checks (p:=entryTest) (throughEntry554 seed) verify554

end Wits.Gaussian.V14.Geo.Bare
