/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0764_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify773 : inspectAll (fun n => entryTest (773+n)) 3 = true := Fast.entries_of (g := fun n => 773+n) (by decide +kernel)

theorem throughEntry776 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 776, entryTest i = true := add_checks (p:=entryTest) (throughEntry773 seed) verify773

theorem verify776 : inspectAll (fun n => entryTest (776+n)) 3 = true := Fast.entries_of (g := fun n => 776+n) (by decide +kernel)

theorem throughEntry779 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 779, entryTest i = true := add_checks (p:=entryTest) (throughEntry776 seed) verify776

theorem verify779 : inspectAll (fun n => entryTest (779+n)) 3 = true := Fast.entries_of (g := fun n => 779+n) (by decide +kernel)

theorem throughEntry782 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 782, entryTest i = true := add_checks (p:=entryTest) (throughEntry779 seed) verify779

end Wits.Gaussian.V14.Geo.Bare
