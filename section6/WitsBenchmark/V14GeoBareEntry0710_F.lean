/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0701_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify710 : inspectAll (fun n => entryTest (710+n)) 3 = true := Fast.entries_of (g := fun n => 710+n) (by decide +kernel)

theorem throughEntry713 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 713, entryTest i = true := add_checks (p:=entryTest) (throughEntry710 seed) verify710

theorem verify713 : inspectAll (fun n => entryTest (713+n)) 3 = true := Fast.entries_of (g := fun n => 713+n) (by decide +kernel)

theorem throughEntry716 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 716, entryTest i = true := add_checks (p:=entryTest) (throughEntry713 seed) verify713

theorem verify716 : inspectAll (fun n => entryTest (716+n)) 3 = true := Fast.entries_of (g := fun n => 716+n) (by decide +kernel)

theorem throughEntry719 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 719, entryTest i = true := add_checks (p:=entryTest) (throughEntry716 seed) verify716

end Wits.Gaussian.V14.Geo.Bare
