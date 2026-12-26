/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0890_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify899 : inspectAll (fun n => entryTest (899+n)) 3 = true := Fast.entries_of (g := fun n => 899+n) (by decide +kernel)

theorem throughEntry902 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 902, entryTest i = true := add_checks (p:=entryTest) (throughEntry899 seed) verify899

theorem verify902 : inspectAll (fun n => entryTest (902+n)) 3 = true := Fast.entries_of (g := fun n => 902+n) (by decide +kernel)

theorem throughEntry905 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 905, entryTest i = true := add_checks (p:=entryTest) (throughEntry902 seed) verify902

theorem verify905 : inspectAll (fun n => entryTest (905+n)) 3 = true := Fast.entries_of (g := fun n => 905+n) (by decide +kernel)

theorem throughEntry908 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 908, entryTest i = true := add_checks (p:=entryTest) (throughEntry905 seed) verify905

end Wits.Gaussian.V14.Geo.Bare
