/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0485_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify494 : inspectAll (fun n => entryTest (494+n)) 3 = true := Fast.entries_of (g := fun n => 494+n) (by decide +kernel)

theorem throughEntry497 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 497, entryTest i = true := add_checks (p:=entryTest) (throughEntry494 seed) verify494

theorem verify497 : inspectAll (fun n => entryTest (497+n)) 3 = true := Fast.entries_of (g := fun n => 497+n) (by decide +kernel)

theorem throughEntry500 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 500, entryTest i = true := add_checks (p:=entryTest) (throughEntry497 seed) verify497

theorem verify500 : inspectAll (fun n => entryTest (500+n)) 3 = true := Fast.entries_of (g := fun n => 500+n) (by decide +kernel)

theorem throughEntry503 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 503, entryTest i = true := add_checks (p:=entryTest) (throughEntry500 seed) verify500

end Wits.Gaussian.V14.Geo.Bare
