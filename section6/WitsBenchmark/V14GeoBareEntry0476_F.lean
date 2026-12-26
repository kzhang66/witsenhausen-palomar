/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0467_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify476 : inspectAll (fun n => entryTest (476+n)) 3 = true := Fast.entries_of (g := fun n => 476+n) (by decide +kernel)

theorem throughEntry479 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 479, entryTest i = true := add_checks (p:=entryTest) (throughEntry476 seed) verify476

theorem verify479 : inspectAll (fun n => entryTest (479+n)) 3 = true := Fast.entries_of (g := fun n => 479+n) (by decide +kernel)

theorem throughEntry482 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 482, entryTest i = true := add_checks (p:=entryTest) (throughEntry479 seed) verify479

theorem verify482 : inspectAll (fun n => entryTest (482+n)) 3 = true := Fast.entries_of (g := fun n => 482+n) (by decide +kernel)

theorem throughEntry485 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 485, entryTest i = true := add_checks (p:=entryTest) (throughEntry482 seed) verify482

end Wits.Gaussian.V14.Geo.Bare
