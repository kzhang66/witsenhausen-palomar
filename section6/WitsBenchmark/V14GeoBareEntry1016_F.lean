/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry1007_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1016 : inspectAll (fun n => entryTest (1016+n)) 3 = true := Fast.entries_of (g := fun n => 1016+n) (by decide +kernel)

theorem throughEntry1019 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1019, entryTest i = true := add_checks (p:=entryTest) (throughEntry1016 seed) verify1016

theorem verify1019 : inspectAll (fun n => entryTest (1019+n)) 3 = true := Fast.entries_of (g := fun n => 1019+n) (by decide +kernel)

theorem throughEntry1022 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1022, entryTest i = true := add_checks (p:=entryTest) (throughEntry1019 seed) verify1019

theorem verify1022 : inspectAll (fun n => entryTest (1022+n)) 3 = true := Fast.entries_of (g := fun n => 1022+n) (by decide +kernel)

theorem throughEntry1025 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1025, entryTest i = true := add_checks (p:=entryTest) (throughEntry1022 seed) verify1022

end Wits.Gaussian.V14.Geo.Bare
