/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0791_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify800 : inspectAll (fun n => entryTest (800+n)) 3 = true := Fast.entries_of (g := fun n => 800+n) (by decide +kernel)

theorem throughEntry803 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 803, entryTest i = true := add_checks (p:=entryTest) (throughEntry800 seed) verify800

theorem verify803 : inspectAll (fun n => entryTest (803+n)) 3 = true := Fast.entries_of (g := fun n => 803+n) (by decide +kernel)

theorem throughEntry806 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 806, entryTest i = true := add_checks (p:=entryTest) (throughEntry803 seed) verify803

theorem verify806 : inspectAll (fun n => entryTest (806+n)) 3 = true := Fast.entries_of (g := fun n => 806+n) (by decide +kernel)

theorem throughEntry809 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 809, entryTest i = true := add_checks (p:=entryTest) (throughEntry806 seed) verify806

end Wits.Gaussian.V14.Geo.Bare
