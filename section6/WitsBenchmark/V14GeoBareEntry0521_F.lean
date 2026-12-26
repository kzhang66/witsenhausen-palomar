/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0512_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify521 : inspectAll (fun n => entryTest (521+n)) 3 = true := Fast.entries_of (g := fun n => 521+n) (by decide +kernel)

theorem throughEntry524 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 524, entryTest i = true := add_checks (p:=entryTest) (throughEntry521 seed) verify521

theorem verify524 : inspectAll (fun n => entryTest (524+n)) 3 = true := Fast.entries_of (g := fun n => 524+n) (by decide +kernel)

theorem throughEntry527 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 527, entryTest i = true := add_checks (p:=entryTest) (throughEntry524 seed) verify524

theorem verify527 : inspectAll (fun n => entryTest (527+n)) 3 = true := Fast.entries_of (g := fun n => 527+n) (by decide +kernel)

theorem throughEntry530 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 530, entryTest i = true := add_checks (p:=entryTest) (throughEntry527 seed) verify527

end Wits.Gaussian.V14.Geo.Bare
