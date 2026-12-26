/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0566_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify575 : inspectAll (fun n => entryTest (575+n)) 3 = true := Fast.entries_of (g := fun n => 575+n) (by decide +kernel)

theorem throughEntry578 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 578, entryTest i = true := add_checks (p:=entryTest) (throughEntry575 seed) verify575

theorem verify578 : inspectAll (fun n => entryTest (578+n)) 3 = true := Fast.entries_of (g := fun n => 578+n) (by decide +kernel)

theorem throughEntry581 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 581, entryTest i = true := add_checks (p:=entryTest) (throughEntry578 seed) verify578

theorem verify581 : inspectAll (fun n => entryTest (581+n)) 3 = true := Fast.entries_of (g := fun n => 581+n) (by decide +kernel)

theorem throughEntry584 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 584, entryTest i = true := add_checks (p:=entryTest) (throughEntry581 seed) verify581

end Wits.Gaussian.V14.Geo.Bare
