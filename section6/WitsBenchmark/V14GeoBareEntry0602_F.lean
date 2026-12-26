/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0593_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify602 : inspectAll (fun n => entryTest (602+n)) 3 = true := Fast.entries_of (g := fun n => 602+n) (by decide +kernel)

theorem throughEntry605 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 605, entryTest i = true := add_checks (p:=entryTest) (throughEntry602 seed) verify602

theorem verify605 : inspectAll (fun n => entryTest (605+n)) 3 = true := Fast.entries_of (g := fun n => 605+n) (by decide +kernel)

theorem throughEntry608 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 608, entryTest i = true := add_checks (p:=entryTest) (throughEntry605 seed) verify605

theorem verify608 : inspectAll (fun n => entryTest (608+n)) 3 = true := Fast.entries_of (g := fun n => 608+n) (by decide +kernel)

theorem throughEntry611 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 611, entryTest i = true := add_checks (p:=entryTest) (throughEntry608 seed) verify608

end Wits.Gaussian.V14.Geo.Bare
