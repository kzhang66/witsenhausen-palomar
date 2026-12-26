/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry1034_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1043 : inspectAll (fun n => entryTest (1043+n)) 3 = true := Fast.entries_of (g := fun n => 1043+n) (by decide +kernel)

theorem throughEntry1046 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1046, entryTest i = true := add_checks (p:=entryTest) (throughEntry1043 seed) verify1043

theorem verify1046 : inspectAll (fun n => entryTest (1046+n)) 3 = true := Fast.entries_of (g := fun n => 1046+n) (by decide +kernel)

theorem throughEntry1049 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1049, entryTest i = true := add_checks (p:=entryTest) (throughEntry1046 seed) verify1046

theorem verify1049 : inspectAll (fun n => entryTest (1049+n)) 3 = true := Fast.entries_of (g := fun n => 1049+n) (by decide +kernel)

theorem throughEntry1052 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1052, entryTest i = true := add_checks (p:=entryTest) (throughEntry1049 seed) verify1049

end Wits.Gaussian.V14.Geo.Bare
