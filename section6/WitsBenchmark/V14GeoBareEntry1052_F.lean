/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry1043_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1052 : inspectAll (fun n => entryTest (1052+n)) 3 = true := Fast.entries_of (g := fun n => 1052+n) (by decide +kernel)

theorem throughEntry1055 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1055, entryTest i = true := add_checks (p:=entryTest) (throughEntry1052 seed) verify1052

theorem verify1055 : inspectAll (fun n => entryTest (1055+n)) 3 = true := Fast.entries_of (g := fun n => 1055+n) (by decide +kernel)

theorem throughEntry1058 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1058, entryTest i = true := add_checks (p:=entryTest) (throughEntry1055 seed) verify1055

theorem verify1058 : inspectAll (fun n => entryTest (1058+n)) 3 = true := Fast.entries_of (g := fun n => 1058+n) (by decide +kernel)

theorem throughEntry1061 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1061, entryTest i = true := add_checks (p:=entryTest) (throughEntry1058 seed) verify1058

end Wits.Gaussian.V14.Geo.Bare
