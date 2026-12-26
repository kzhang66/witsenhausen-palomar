/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0665_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify674 : inspectAll (fun n => entryTest (674+n)) 3 = true := Fast.entries_of (g := fun n => 674+n) (by decide +kernel)

theorem throughEntry677 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 677, entryTest i = true := add_checks (p:=entryTest) (throughEntry674 seed) verify674

theorem verify677 : inspectAll (fun n => entryTest (677+n)) 3 = true := Fast.entries_of (g := fun n => 677+n) (by decide +kernel)

theorem throughEntry680 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 680, entryTest i = true := add_checks (p:=entryTest) (throughEntry677 seed) verify677

theorem verify680 : inspectAll (fun n => entryTest (680+n)) 3 = true := Fast.entries_of (g := fun n => 680+n) (by decide +kernel)

theorem throughEntry683 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 683, entryTest i = true := add_checks (p:=entryTest) (throughEntry680 seed) verify680

end Wits.Gaussian.V14.Geo.Bare
