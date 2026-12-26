/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0728_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify737 : inspectAll (fun n => entryTest (737+n)) 3 = true := Fast.entries_of (g := fun n => 737+n) (by decide +kernel)

theorem throughEntry740 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 740, entryTest i = true := add_checks (p:=entryTest) (throughEntry737 seed) verify737

theorem verify740 : inspectAll (fun n => entryTest (740+n)) 3 = true := Fast.entries_of (g := fun n => 740+n) (by decide +kernel)

theorem throughEntry743 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 743, entryTest i = true := add_checks (p:=entryTest) (throughEntry740 seed) verify740

theorem verify743 : inspectAll (fun n => entryTest (743+n)) 3 = true := Fast.entries_of (g := fun n => 743+n) (by decide +kernel)

theorem throughEntry746 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 746, entryTest i = true := add_checks (p:=entryTest) (throughEntry743 seed) verify743

end Wits.Gaussian.V14.Geo.Bare
