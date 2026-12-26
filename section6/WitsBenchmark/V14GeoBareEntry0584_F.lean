/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0575_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify584 : inspectAll (fun n => entryTest (584+n)) 3 = true := Fast.entries_of (g := fun n => 584+n) (by decide +kernel)

theorem throughEntry587 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 587, entryTest i = true := add_checks (p:=entryTest) (throughEntry584 seed) verify584

theorem verify587 : inspectAll (fun n => entryTest (587+n)) 3 = true := Fast.entries_of (g := fun n => 587+n) (by decide +kernel)

theorem throughEntry590 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 590, entryTest i = true := add_checks (p:=entryTest) (throughEntry587 seed) verify587

theorem verify590 : inspectAll (fun n => entryTest (590+n)) 3 = true := Fast.entries_of (g := fun n => 590+n) (by decide +kernel)

theorem throughEntry593 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 593, entryTest i = true := add_checks (p:=entryTest) (throughEntry590 seed) verify590

end Wits.Gaussian.V14.Geo.Bare
