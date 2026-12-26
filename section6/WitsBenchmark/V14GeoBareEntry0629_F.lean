/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0620_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify629 : inspectAll (fun n => entryTest (629+n)) 3 = true := Fast.entries_of (g := fun n => 629+n) (by decide +kernel)

theorem throughEntry632 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 632, entryTest i = true := add_checks (p:=entryTest) (throughEntry629 seed) verify629

theorem verify632 : inspectAll (fun n => entryTest (632+n)) 3 = true := Fast.entries_of (g := fun n => 632+n) (by decide +kernel)

theorem throughEntry635 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 635, entryTest i = true := add_checks (p:=entryTest) (throughEntry632 seed) verify632

theorem verify635 : inspectAll (fun n => entryTest (635+n)) 3 = true := Fast.entries_of (g := fun n => 635+n) (by decide +kernel)

theorem throughEntry638 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 638, entryTest i = true := add_checks (p:=entryTest) (throughEntry635 seed) verify635

end Wits.Gaussian.V14.Geo.Bare
