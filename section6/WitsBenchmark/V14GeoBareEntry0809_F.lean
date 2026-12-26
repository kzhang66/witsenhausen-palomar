/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0800_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify809 : inspectAll (fun n => entryTest (809+n)) 3 = true := Fast.entries_of (g := fun n => 809+n) (by decide +kernel)

theorem throughEntry812 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 812, entryTest i = true := add_checks (p:=entryTest) (throughEntry809 seed) verify809

theorem verify812 : inspectAll (fun n => entryTest (812+n)) 3 = true := Fast.entries_of (g := fun n => 812+n) (by decide +kernel)

theorem throughEntry815 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 815, entryTest i = true := add_checks (p:=entryTest) (throughEntry812 seed) verify812

theorem verify815 : inspectAll (fun n => entryTest (815+n)) 3 = true := Fast.entries_of (g := fun n => 815+n) (by decide +kernel)

theorem throughEntry818 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 818, entryTest i = true := add_checks (p:=entryTest) (throughEntry815 seed) verify815

end Wits.Gaussian.V14.Geo.Bare
