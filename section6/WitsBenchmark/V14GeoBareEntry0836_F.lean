/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0827_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify836 : inspectAll (fun n => entryTest (836+n)) 3 = true := Fast.entries_of (g := fun n => 836+n) (by decide +kernel)

theorem throughEntry839 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 839, entryTest i = true := add_checks (p:=entryTest) (throughEntry836 seed) verify836

theorem verify839 : inspectAll (fun n => entryTest (839+n)) 3 = true := Fast.entries_of (g := fun n => 839+n) (by decide +kernel)

theorem throughEntry842 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 842, entryTest i = true := add_checks (p:=entryTest) (throughEntry839 seed) verify839

theorem verify842 : inspectAll (fun n => entryTest (842+n)) 3 = true := Fast.entries_of (g := fun n => 842+n) (by decide +kernel)

theorem throughEntry845 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 845, entryTest i = true := add_checks (p:=entryTest) (throughEntry842 seed) verify842

end Wits.Gaussian.V14.Geo.Bare
