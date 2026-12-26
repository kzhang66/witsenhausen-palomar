/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry1070_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1079 : inspectAll (fun n => entryTest (1079+n)) 3 = true := Fast.entries_of (g := fun n => 1079+n) (by decide +kernel)

theorem throughEntry1082 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1082, entryTest i = true := add_checks (p:=entryTest) (throughEntry1079 seed) verify1079

theorem verify1082 : inspectAll (fun n => entryTest (1082+n)) 3 = true := Fast.entries_of (g := fun n => 1082+n) (by decide +kernel)

theorem throughEntry1085 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1085, entryTest i = true := add_checks (p:=entryTest) (throughEntry1082 seed) verify1082

theorem verify1085 : inspectAll (fun n => entryTest (1085+n)) 1 = true := Fast.entries_of (g := fun n => 1085+n) (by decide +kernel)

theorem throughEntry1086 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1086, entryTest i = true := add_checks (p:=entryTest) (throughEntry1085 seed) verify1085

end Wits.Gaussian.V14.Geo.Bare
