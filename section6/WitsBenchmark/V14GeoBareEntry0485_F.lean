/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0476_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify485 : inspectAll (fun n => entryTest (485+n)) 3 = true := Fast.entries_of (g := fun n => 485+n) (by decide +kernel)

theorem throughEntry488 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 488, entryTest i = true := add_checks (p:=entryTest) (throughEntry485 seed) verify485

theorem verify488 : inspectAll (fun n => entryTest (488+n)) 3 = true := Fast.entries_of (g := fun n => 488+n) (by decide +kernel)

theorem throughEntry491 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 491, entryTest i = true := add_checks (p:=entryTest) (throughEntry488 seed) verify488

theorem verify491 : inspectAll (fun n => entryTest (491+n)) 3 = true := Fast.entries_of (g := fun n => 491+n) (by decide +kernel)

theorem throughEntry494 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 494, entryTest i = true := add_checks (p:=entryTest) (throughEntry491 seed) verify491

end Wits.Gaussian.V14.Geo.Bare
