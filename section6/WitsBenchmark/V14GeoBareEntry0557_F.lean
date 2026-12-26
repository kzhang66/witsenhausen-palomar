/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0548_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify557 : inspectAll (fun n => entryTest (557+n)) 3 = true := Fast.entries_of (g := fun n => 557+n) (by decide +kernel)

theorem throughEntry560 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 560, entryTest i = true := add_checks (p:=entryTest) (throughEntry557 seed) verify557

theorem verify560 : inspectAll (fun n => entryTest (560+n)) 3 = true := Fast.entries_of (g := fun n => 560+n) (by decide +kernel)

theorem throughEntry563 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 563, entryTest i = true := add_checks (p:=entryTest) (throughEntry560 seed) verify560

theorem verify563 : inspectAll (fun n => entryTest (563+n)) 3 = true := Fast.entries_of (g := fun n => 563+n) (by decide +kernel)

theorem throughEntry566 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 566, entryTest i = true := add_checks (p:=entryTest) (throughEntry563 seed) verify563

end Wits.Gaussian.V14.Geo.Bare
