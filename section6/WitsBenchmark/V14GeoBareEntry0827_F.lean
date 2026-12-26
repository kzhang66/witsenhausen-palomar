/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0818_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify827 : inspectAll (fun n => entryTest (827+n)) 3 = true := Fast.entries_of (g := fun n => 827+n) (by decide +kernel)

theorem throughEntry830 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 830, entryTest i = true := add_checks (p:=entryTest) (throughEntry827 seed) verify827

theorem verify830 : inspectAll (fun n => entryTest (830+n)) 3 = true := Fast.entries_of (g := fun n => 830+n) (by decide +kernel)

theorem throughEntry833 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 833, entryTest i = true := add_checks (p:=entryTest) (throughEntry830 seed) verify830

theorem verify833 : inspectAll (fun n => entryTest (833+n)) 3 = true := Fast.entries_of (g := fun n => 833+n) (by decide +kernel)

theorem throughEntry836 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 836, entryTest i = true := add_checks (p:=entryTest) (throughEntry833 seed) verify833

end Wits.Gaussian.V14.Geo.Bare
