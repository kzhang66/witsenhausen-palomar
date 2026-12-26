/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0530_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify539 : inspectAll (fun n => entryTest (539+n)) 3 = true := Fast.entries_of (g := fun n => 539+n) (by decide +kernel)

theorem throughEntry542 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 542, entryTest i = true := add_checks (p:=entryTest) (throughEntry539 seed) verify539

theorem verify542 : inspectAll (fun n => entryTest (542+n)) 3 = true := Fast.entries_of (g := fun n => 542+n) (by decide +kernel)

theorem throughEntry545 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 545, entryTest i = true := add_checks (p:=entryTest) (throughEntry542 seed) verify542

theorem verify545 : inspectAll (fun n => entryTest (545+n)) 3 = true := Fast.entries_of (g := fun n => 545+n) (by decide +kernel)

theorem throughEntry548 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 548, entryTest i = true := add_checks (p:=entryTest) (throughEntry545 seed) verify545

end Wits.Gaussian.V14.Geo.Bare
