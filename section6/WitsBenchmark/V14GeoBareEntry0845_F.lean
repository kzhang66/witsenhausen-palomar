/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0836_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify845 : inspectAll (fun n => entryTest (845+n)) 3 = true := Fast.entries_of (g := fun n => 845+n) (by decide +kernel)

theorem throughEntry848 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 848, entryTest i = true := add_checks (p:=entryTest) (throughEntry845 seed) verify845

theorem verify848 : inspectAll (fun n => entryTest (848+n)) 3 = true := Fast.entries_of (g := fun n => 848+n) (by decide +kernel)

theorem throughEntry851 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 851, entryTest i = true := add_checks (p:=entryTest) (throughEntry848 seed) verify848

theorem verify851 : inspectAll (fun n => entryTest (851+n)) 3 = true := Fast.entries_of (g := fun n => 851+n) (by decide +kernel)

theorem throughEntry854 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 854, entryTest i = true := add_checks (p:=entryTest) (throughEntry851 seed) verify851

end Wits.Gaussian.V14.Geo.Bare
