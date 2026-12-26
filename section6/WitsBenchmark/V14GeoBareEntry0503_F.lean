/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0494_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify503 : inspectAll (fun n => entryTest (503+n)) 3 = true := Fast.entries_of (g := fun n => 503+n) (by decide +kernel)

theorem throughEntry506 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 506, entryTest i = true := add_checks (p:=entryTest) (throughEntry503 seed) verify503

theorem verify506 : inspectAll (fun n => entryTest (506+n)) 3 = true := Fast.entries_of (g := fun n => 506+n) (by decide +kernel)

theorem throughEntry509 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 509, entryTest i = true := add_checks (p:=entryTest) (throughEntry506 seed) verify506

theorem verify509 : inspectAll (fun n => entryTest (509+n)) 3 = true := Fast.entries_of (g := fun n => 509+n) (by decide +kernel)

theorem throughEntry512 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 512, entryTest i = true := add_checks (p:=entryTest) (throughEntry509 seed) verify509

end Wits.Gaussian.V14.Geo.Bare
