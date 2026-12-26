/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0629_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify638 : inspectAll (fun n => entryTest (638+n)) 3 = true := Fast.entries_of (g := fun n => 638+n) (by decide +kernel)

theorem throughEntry641 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 641, entryTest i = true := add_checks (p:=entryTest) (throughEntry638 seed) verify638

theorem verify641 : inspectAll (fun n => entryTest (641+n)) 3 = true := Fast.entries_of (g := fun n => 641+n) (by decide +kernel)

theorem throughEntry644 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 644, entryTest i = true := add_checks (p:=entryTest) (throughEntry641 seed) verify641

theorem verify644 : inspectAll (fun n => entryTest (644+n)) 3 = true := Fast.entries_of (g := fun n => 644+n) (by decide +kernel)

theorem throughEntry647 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 647, entryTest i = true := add_checks (p:=entryTest) (throughEntry644 seed) verify644

end Wits.Gaussian.V14.Geo.Bare
