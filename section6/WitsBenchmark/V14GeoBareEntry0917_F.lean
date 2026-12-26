/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0908_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify917 : inspectAll (fun n => entryTest (917+n)) 3 = true := Fast.entries_of (g := fun n => 917+n) (by decide +kernel)

theorem throughEntry920 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 920, entryTest i = true := add_checks (p:=entryTest) (throughEntry917 seed) verify917

theorem verify920 : inspectAll (fun n => entryTest (920+n)) 3 = true := Fast.entries_of (g := fun n => 920+n) (by decide +kernel)

theorem throughEntry923 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 923, entryTest i = true := add_checks (p:=entryTest) (throughEntry920 seed) verify920

theorem verify923 : inspectAll (fun n => entryTest (923+n)) 3 = true := Fast.entries_of (g := fun n => 923+n) (by decide +kernel)

theorem throughEntry926 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 926, entryTest i = true := add_checks (p:=entryTest) (throughEntry923 seed) verify923

end Wits.Gaussian.V14.Geo.Bare
