/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry1052_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1061 : inspectAll (fun n => entryTest (1061+n)) 3 = true := Fast.entries_of (g := fun n => 1061+n) (by decide +kernel)

theorem throughEntry1064 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1064, entryTest i = true := add_checks (p:=entryTest) (throughEntry1061 seed) verify1061

theorem verify1064 : inspectAll (fun n => entryTest (1064+n)) 3 = true := Fast.entries_of (g := fun n => 1064+n) (by decide +kernel)

theorem throughEntry1067 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1067, entryTest i = true := add_checks (p:=entryTest) (throughEntry1064 seed) verify1064

theorem verify1067 : inspectAll (fun n => entryTest (1067+n)) 3 = true := Fast.entries_of (g := fun n => 1067+n) (by decide +kernel)

theorem throughEntry1070 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1070, entryTest i = true := add_checks (p:=entryTest) (throughEntry1067 seed) verify1067

end Wits.Gaussian.V14.Geo.Bare
