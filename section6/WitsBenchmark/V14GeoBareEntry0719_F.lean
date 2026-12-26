/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0710_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify719 : inspectAll (fun n => entryTest (719+n)) 3 = true := Fast.entries_of (g := fun n => 719+n) (by decide +kernel)

theorem throughEntry722 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 722, entryTest i = true := add_checks (p:=entryTest) (throughEntry719 seed) verify719

theorem verify722 : inspectAll (fun n => entryTest (722+n)) 3 = true := Fast.entries_of (g := fun n => 722+n) (by decide +kernel)

theorem throughEntry725 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 725, entryTest i = true := add_checks (p:=entryTest) (throughEntry722 seed) verify722

theorem verify725 : inspectAll (fun n => entryTest (725+n)) 3 = true := Fast.entries_of (g := fun n => 725+n) (by decide +kernel)

theorem throughEntry728 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 728, entryTest i = true := add_checks (p:=entryTest) (throughEntry725 seed) verify725

end Wits.Gaussian.V14.Geo.Bare
