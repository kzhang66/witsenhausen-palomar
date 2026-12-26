/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0692_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify701 : inspectAll (fun n => entryTest (701+n)) 3 = true := Fast.entries_of (g := fun n => 701+n) (by decide +kernel)

theorem throughEntry704 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 704, entryTest i = true := add_checks (p:=entryTest) (throughEntry701 seed) verify701

theorem verify704 : inspectAll (fun n => entryTest (704+n)) 3 = true := Fast.entries_of (g := fun n => 704+n) (by decide +kernel)

theorem throughEntry707 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 707, entryTest i = true := add_checks (p:=entryTest) (throughEntry704 seed) verify704

theorem verify707 : inspectAll (fun n => entryTest (707+n)) 3 = true := Fast.entries_of (g := fun n => 707+n) (by decide +kernel)

theorem throughEntry710 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 710, entryTest i = true := add_checks (p:=entryTest) (throughEntry707 seed) verify707

end Wits.Gaussian.V14.Geo.Bare
