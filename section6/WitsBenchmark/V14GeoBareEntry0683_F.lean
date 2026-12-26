/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0674_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify683 : inspectAll (fun n => entryTest (683+n)) 3 = true := Fast.entries_of (g := fun n => 683+n) (by decide +kernel)

theorem throughEntry686 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 686, entryTest i = true := add_checks (p:=entryTest) (throughEntry683 seed) verify683

theorem verify686 : inspectAll (fun n => entryTest (686+n)) 3 = true := Fast.entries_of (g := fun n => 686+n) (by decide +kernel)

theorem throughEntry689 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 689, entryTest i = true := add_checks (p:=entryTest) (throughEntry686 seed) verify686

theorem verify689 : inspectAll (fun n => entryTest (689+n)) 3 = true := Fast.entries_of (g := fun n => 689+n) (by decide +kernel)

theorem throughEntry692 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 692, entryTest i = true := add_checks (p:=entryTest) (throughEntry689 seed) verify689

end Wits.Gaussian.V14.Geo.Bare
