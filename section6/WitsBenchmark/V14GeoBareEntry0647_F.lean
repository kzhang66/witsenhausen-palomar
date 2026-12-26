/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0638_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify647 : inspectAll (fun n => entryTest (647+n)) 3 = true := Fast.entries_of (g := fun n => 647+n) (by decide +kernel)

theorem throughEntry650 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 650, entryTest i = true := add_checks (p:=entryTest) (throughEntry647 seed) verify647

theorem verify650 : inspectAll (fun n => entryTest (650+n)) 3 = true := Fast.entries_of (g := fun n => 650+n) (by decide +kernel)

theorem throughEntry653 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 653, entryTest i = true := add_checks (p:=entryTest) (throughEntry650 seed) verify650

theorem verify653 : inspectAll (fun n => entryTest (653+n)) 3 = true := Fast.entries_of (g := fun n => 653+n) (by decide +kernel)

theorem throughEntry656 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 656, entryTest i = true := add_checks (p:=entryTest) (throughEntry653 seed) verify653

end Wits.Gaussian.V14.Geo.Bare
