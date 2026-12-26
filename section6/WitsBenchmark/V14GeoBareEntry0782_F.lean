/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0773_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify782 : inspectAll (fun n => entryTest (782+n)) 3 = true := Fast.entries_of (g := fun n => 782+n) (by decide +kernel)

theorem throughEntry785 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 785, entryTest i = true := add_checks (p:=entryTest) (throughEntry782 seed) verify782

theorem verify785 : inspectAll (fun n => entryTest (785+n)) 3 = true := Fast.entries_of (g := fun n => 785+n) (by decide +kernel)

theorem throughEntry788 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 788, entryTest i = true := add_checks (p:=entryTest) (throughEntry785 seed) verify785

theorem verify788 : inspectAll (fun n => entryTest (788+n)) 3 = true := Fast.entries_of (g := fun n => 788+n) (by decide +kernel)

theorem throughEntry791 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 791, entryTest i = true := add_checks (p:=entryTest) (throughEntry788 seed) verify788

end Wits.Gaussian.V14.Geo.Bare
