/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0584_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify593 : inspectAll (fun n => entryTest (593+n)) 3 = true := Fast.entries_of (g := fun n => 593+n) (by decide +kernel)

theorem throughEntry596 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 596, entryTest i = true := add_checks (p:=entryTest) (throughEntry593 seed) verify593

theorem verify596 : inspectAll (fun n => entryTest (596+n)) 3 = true := Fast.entries_of (g := fun n => 596+n) (by decide +kernel)

theorem throughEntry599 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 599, entryTest i = true := add_checks (p:=entryTest) (throughEntry596 seed) verify596

theorem verify599 : inspectAll (fun n => entryTest (599+n)) 3 = true := Fast.entries_of (g := fun n => 599+n) (by decide +kernel)

theorem throughEntry602 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 602, entryTest i = true := add_checks (p:=entryTest) (throughEntry599 seed) verify599

end Wits.Gaussian.V14.Geo.Bare
