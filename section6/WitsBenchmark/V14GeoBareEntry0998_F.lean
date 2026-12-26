/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0989_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify998 : inspectAll (fun n => entryTest (998+n)) 3 = true := Fast.entries_of (g := fun n => 998+n) (by decide +kernel)

theorem throughEntry1001 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1001, entryTest i = true := add_checks (p:=entryTest) (throughEntry998 seed) verify998

theorem verify1001 : inspectAll (fun n => entryTest (1001+n)) 3 = true := Fast.entries_of (g := fun n => 1001+n) (by decide +kernel)

theorem throughEntry1004 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1004, entryTest i = true := add_checks (p:=entryTest) (throughEntry1001 seed) verify1001

theorem verify1004 : inspectAll (fun n => entryTest (1004+n)) 3 = true := Fast.entries_of (g := fun n => 1004+n) (by decide +kernel)

theorem throughEntry1007 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1007, entryTest i = true := add_checks (p:=entryTest) (throughEntry1004 seed) verify1004

end Wits.Gaussian.V14.Geo.Bare
