/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry1025_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1034 : inspectAll (fun n => entryTest (1034+n)) 3 = true := Fast.entries_of (g := fun n => 1034+n) (by decide +kernel)

theorem throughEntry1037 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1037, entryTest i = true := add_checks (p:=entryTest) (throughEntry1034 seed) verify1034

theorem verify1037 : inspectAll (fun n => entryTest (1037+n)) 3 = true := Fast.entries_of (g := fun n => 1037+n) (by decide +kernel)

theorem throughEntry1040 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1040, entryTest i = true := add_checks (p:=entryTest) (throughEntry1037 seed) verify1037

theorem verify1040 : inspectAll (fun n => entryTest (1040+n)) 3 = true := Fast.entries_of (g := fun n => 1040+n) (by decide +kernel)

theorem throughEntry1043 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1043, entryTest i = true := add_checks (p:=entryTest) (throughEntry1040 seed) verify1040

end Wits.Gaussian.V14.Geo.Bare
