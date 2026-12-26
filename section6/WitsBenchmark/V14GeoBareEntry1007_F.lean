/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0998_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1007 : inspectAll (fun n => entryTest (1007+n)) 3 = true := Fast.entries_of (g := fun n => 1007+n) (by decide +kernel)

theorem throughEntry1010 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1010, entryTest i = true := add_checks (p:=entryTest) (throughEntry1007 seed) verify1007

theorem verify1010 : inspectAll (fun n => entryTest (1010+n)) 3 = true := Fast.entries_of (g := fun n => 1010+n) (by decide +kernel)

theorem throughEntry1013 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1013, entryTest i = true := add_checks (p:=entryTest) (throughEntry1010 seed) verify1010

theorem verify1013 : inspectAll (fun n => entryTest (1013+n)) 3 = true := Fast.entries_of (g := fun n => 1013+n) (by decide +kernel)

theorem throughEntry1016 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1016, entryTest i = true := add_checks (p:=entryTest) (throughEntry1013 seed) verify1013

end Wits.Gaussian.V14.Geo.Bare
