/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0440_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify449 : inspectAll (fun n => entryTest (449+n)) 3 = true := Fast.entries_of (g := fun n => 449+n) (by decide +kernel)

theorem throughEntry452 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 452, entryTest i = true := add_checks (p:=entryTest) (throughEntry449 seed) verify449

theorem verify452 : inspectAll (fun n => entryTest (452+n)) 3 = true := Fast.entries_of (g := fun n => 452+n) (by decide +kernel)

theorem throughEntry455 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 455, entryTest i = true := add_checks (p:=entryTest) (throughEntry452 seed) verify452

theorem verify455 : inspectAll (fun n => entryTest (455+n)) 3 = true := Fast.entries_of (g := fun n => 455+n) (by decide +kernel)

theorem throughEntry458 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 458, entryTest i = true := add_checks (p:=entryTest) (throughEntry455 seed) verify455

end Wits.Gaussian.V14.Geo.Bare
