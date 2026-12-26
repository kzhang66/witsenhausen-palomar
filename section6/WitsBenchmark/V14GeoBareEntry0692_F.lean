/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0683_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify692 : inspectAll (fun n => entryTest (692+n)) 3 = true := Fast.entries_of (g := fun n => 692+n) (by decide +kernel)

theorem throughEntry695 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 695, entryTest i = true := add_checks (p:=entryTest) (throughEntry692 seed) verify692

theorem verify695 : inspectAll (fun n => entryTest (695+n)) 3 = true := Fast.entries_of (g := fun n => 695+n) (by decide +kernel)

theorem throughEntry698 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 698, entryTest i = true := add_checks (p:=entryTest) (throughEntry695 seed) verify695

theorem verify698 : inspectAll (fun n => entryTest (698+n)) 3 = true := Fast.entries_of (g := fun n => 698+n) (by decide +kernel)

theorem throughEntry701 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 701, entryTest i = true := add_checks (p:=entryTest) (throughEntry698 seed) verify698

end Wits.Gaussian.V14.Geo.Bare
