/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0809_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify818 : inspectAll (fun n => entryTest (818+n)) 3 = true := Fast.entries_of (g := fun n => 818+n) (by decide +kernel)

theorem throughEntry821 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 821, entryTest i = true := add_checks (p:=entryTest) (throughEntry818 seed) verify818

theorem verify821 : inspectAll (fun n => entryTest (821+n)) 3 = true := Fast.entries_of (g := fun n => 821+n) (by decide +kernel)

theorem throughEntry824 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 824, entryTest i = true := add_checks (p:=entryTest) (throughEntry821 seed) verify821

theorem verify824 : inspectAll (fun n => entryTest (824+n)) 3 = true := Fast.entries_of (g := fun n => 824+n) (by decide +kernel)

theorem throughEntry827 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 827, entryTest i = true := add_checks (p:=entryTest) (throughEntry824 seed) verify824

end Wits.Gaussian.V14.Geo.Bare
