/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0503_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify512 : inspectAll (fun n => entryTest (512+n)) 3 = true := Fast.entries_of (g := fun n => 512+n) (by decide +kernel)

theorem throughEntry515 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 515, entryTest i = true := add_checks (p:=entryTest) (throughEntry512 seed) verify512

theorem verify515 : inspectAll (fun n => entryTest (515+n)) 3 = true := Fast.entries_of (g := fun n => 515+n) (by decide +kernel)

theorem throughEntry518 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 518, entryTest i = true := add_checks (p:=entryTest) (throughEntry515 seed) verify515

theorem verify518 : inspectAll (fun n => entryTest (518+n)) 3 = true := Fast.entries_of (g := fun n => 518+n) (by decide +kernel)

theorem throughEntry521 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 521, entryTest i = true := add_checks (p:=entryTest) (throughEntry518 seed) verify518

end Wits.Gaussian.V14.Geo.Bare
