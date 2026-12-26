/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0458_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify467 : inspectAll (fun n => entryTest (467+n)) 3 = true := Fast.entries_of (g := fun n => 467+n) (by decide +kernel)

theorem throughEntry470 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 470, entryTest i = true := add_checks (p:=entryTest) (throughEntry467 seed) verify467

theorem verify470 : inspectAll (fun n => entryTest (470+n)) 3 = true := Fast.entries_of (g := fun n => 470+n) (by decide +kernel)

theorem throughEntry473 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 473, entryTest i = true := add_checks (p:=entryTest) (throughEntry470 seed) verify470

theorem verify473 : inspectAll (fun n => entryTest (473+n)) 3 = true := Fast.entries_of (g := fun n => 473+n) (by decide +kernel)

theorem throughEntry476 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 476, entryTest i = true := add_checks (p:=entryTest) (throughEntry473 seed) verify473

end Wits.Gaussian.V14.Geo.Bare
