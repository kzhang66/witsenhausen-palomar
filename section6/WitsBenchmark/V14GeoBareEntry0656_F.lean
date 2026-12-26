/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0647_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify656 : inspectAll (fun n => entryTest (656+n)) 3 = true := Fast.entries_of (g := fun n => 656+n) (by decide +kernel)

theorem throughEntry659 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 659, entryTest i = true := add_checks (p:=entryTest) (throughEntry656 seed) verify656

theorem verify659 : inspectAll (fun n => entryTest (659+n)) 3 = true := Fast.entries_of (g := fun n => 659+n) (by decide +kernel)

theorem throughEntry662 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 662, entryTest i = true := add_checks (p:=entryTest) (throughEntry659 seed) verify659

theorem verify662 : inspectAll (fun n => entryTest (662+n)) 3 = true := Fast.entries_of (g := fun n => 662+n) (by decide +kernel)

theorem throughEntry665 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 665, entryTest i = true := add_checks (p:=entryTest) (throughEntry662 seed) verify662

end Wits.Gaussian.V14.Geo.Bare
