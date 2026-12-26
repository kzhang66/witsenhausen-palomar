/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareBands

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify431 : inspectAll (fun n => entryTest (431+n)) 3 = true := Fast.entries_of (g := fun n => 431+n) (by decide +kernel)

theorem throughEntry434 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 434, entryTest i = true := add_checks (p:=entryTest) seed verify431

theorem verify434 : inspectAll (fun n => entryTest (434+n)) 3 = true := Fast.entries_of (g := fun n => 434+n) (by decide +kernel)

theorem throughEntry437 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 437, entryTest i = true := add_checks (p:=entryTest) (throughEntry434 seed) verify434

theorem verify437 : inspectAll (fun n => entryTest (437+n)) 3 = true := Fast.entries_of (g := fun n => 437+n) (by decide +kernel)

theorem throughEntry440 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 440, entryTest i = true := add_checks (p:=entryTest) (throughEntry437 seed) verify437

end Wits.Gaussian.V14.Geo.Bare
