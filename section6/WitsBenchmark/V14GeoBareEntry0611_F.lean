/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0602_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify611 : inspectAll (fun n => entryTest (611+n)) 3 = true := Fast.entries_of (g := fun n => 611+n) (by decide +kernel)

theorem throughEntry614 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 614, entryTest i = true := add_checks (p:=entryTest) (throughEntry611 seed) verify611

theorem verify614 : inspectAll (fun n => entryTest (614+n)) 3 = true := Fast.entries_of (g := fun n => 614+n) (by decide +kernel)

theorem throughEntry617 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 617, entryTest i = true := add_checks (p:=entryTest) (throughEntry614 seed) verify614

theorem verify617 : inspectAll (fun n => entryTest (617+n)) 3 = true := Fast.entries_of (g := fun n => 617+n) (by decide +kernel)

theorem throughEntry620 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 620, entryTest i = true := add_checks (p:=entryTest) (throughEntry617 seed) verify617

end Wits.Gaussian.V14.Geo.Bare
