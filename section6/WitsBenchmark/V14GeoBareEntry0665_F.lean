/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0656_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify665 : inspectAll (fun n => entryTest (665+n)) 3 = true := Fast.entries_of (g := fun n => 665+n) (by decide +kernel)

theorem throughEntry668 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 668, entryTest i = true := add_checks (p:=entryTest) (throughEntry665 seed) verify665

theorem verify668 : inspectAll (fun n => entryTest (668+n)) 3 = true := Fast.entries_of (g := fun n => 668+n) (by decide +kernel)

theorem throughEntry671 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 671, entryTest i = true := add_checks (p:=entryTest) (throughEntry668 seed) verify668

theorem verify671 : inspectAll (fun n => entryTest (671+n)) 3 = true := Fast.entries_of (g := fun n => 671+n) (by decide +kernel)

theorem throughEntry674 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 674, entryTest i = true := add_checks (p:=entryTest) (throughEntry671 seed) verify671

end Wits.Gaussian.V14.Geo.Bare
