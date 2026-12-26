/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0719_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify728 : inspectAll (fun n => entryTest (728+n)) 3 = true := Fast.entries_of (g := fun n => 728+n) (by decide +kernel)

theorem throughEntry731 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 731, entryTest i = true := add_checks (p:=entryTest) (throughEntry728 seed) verify728

theorem verify731 : inspectAll (fun n => entryTest (731+n)) 3 = true := Fast.entries_of (g := fun n => 731+n) (by decide +kernel)

theorem throughEntry734 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 734, entryTest i = true := add_checks (p:=entryTest) (throughEntry731 seed) verify731

theorem verify734 : inspectAll (fun n => entryTest (734+n)) 3 = true := Fast.entries_of (g := fun n => 734+n) (by decide +kernel)

theorem throughEntry737 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 737, entryTest i = true := add_checks (p:=entryTest) (throughEntry734 seed) verify734

end Wits.Gaussian.V14.Geo.Bare
