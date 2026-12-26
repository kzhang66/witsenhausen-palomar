/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0782_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify791 : inspectAll (fun n => entryTest (791+n)) 3 = true := Fast.entries_of (g := fun n => 791+n) (by decide +kernel)

theorem throughEntry794 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 794, entryTest i = true := add_checks (p:=entryTest) (throughEntry791 seed) verify791

theorem verify794 : inspectAll (fun n => entryTest (794+n)) 3 = true := Fast.entries_of (g := fun n => 794+n) (by decide +kernel)

theorem throughEntry797 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 797, entryTest i = true := add_checks (p:=entryTest) (throughEntry794 seed) verify794

theorem verify797 : inspectAll (fun n => entryTest (797+n)) 3 = true := Fast.entries_of (g := fun n => 797+n) (by decide +kernel)

theorem throughEntry800 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 800, entryTest i = true := add_checks (p:=entryTest) (throughEntry797 seed) verify797

end Wits.Gaussian.V14.Geo.Bare
