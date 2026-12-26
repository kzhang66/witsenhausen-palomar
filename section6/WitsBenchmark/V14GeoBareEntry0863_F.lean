/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0854_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify863 : inspectAll (fun n => entryTest (863+n)) 3 = true := Fast.entries_of (g := fun n => 863+n) (by decide +kernel)

theorem throughEntry866 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 866, entryTest i = true := add_checks (p:=entryTest) (throughEntry863 seed) verify863

theorem verify866 : inspectAll (fun n => entryTest (866+n)) 3 = true := Fast.entries_of (g := fun n => 866+n) (by decide +kernel)

theorem throughEntry869 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 869, entryTest i = true := add_checks (p:=entryTest) (throughEntry866 seed) verify866

theorem verify869 : inspectAll (fun n => entryTest (869+n)) 3 = true := Fast.entries_of (g := fun n => 869+n) (by decide +kernel)

theorem throughEntry872 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 872, entryTest i = true := add_checks (p:=entryTest) (throughEntry869 seed) verify869

end Wits.Gaussian.V14.Geo.Bare
