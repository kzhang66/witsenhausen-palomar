/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry1061_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1070 : inspectAll (fun n => entryTest (1070+n)) 3 = true := Fast.entries_of (g := fun n => 1070+n) (by decide +kernel)

theorem throughEntry1073 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1073, entryTest i = true := add_checks (p:=entryTest) (throughEntry1070 seed) verify1070

theorem verify1073 : inspectAll (fun n => entryTest (1073+n)) 3 = true := Fast.entries_of (g := fun n => 1073+n) (by decide +kernel)

theorem throughEntry1076 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1076, entryTest i = true := add_checks (p:=entryTest) (throughEntry1073 seed) verify1073

theorem verify1076 : inspectAll (fun n => entryTest (1076+n)) 3 = true := Fast.entries_of (g := fun n => 1076+n) (by decide +kernel)

theorem throughEntry1079 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1079, entryTest i = true := add_checks (p:=entryTest) (throughEntry1076 seed) verify1076

end Wits.Gaussian.V14.Geo.Bare
