/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0449_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify458 : inspectAll (fun n => entryTest (458+n)) 3 = true := Fast.entries_of (g := fun n => 458+n) (by decide +kernel)

theorem throughEntry461 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 461, entryTest i = true := add_checks (p:=entryTest) (throughEntry458 seed) verify458

theorem verify461 : inspectAll (fun n => entryTest (461+n)) 3 = true := Fast.entries_of (g := fun n => 461+n) (by decide +kernel)

theorem throughEntry464 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 464, entryTest i = true := add_checks (p:=entryTest) (throughEntry461 seed) verify461

theorem verify464 : inspectAll (fun n => entryTest (464+n)) 3 = true := Fast.entries_of (g := fun n => 464+n) (by decide +kernel)

theorem throughEntry467 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 467, entryTest i = true := add_checks (p:=entryTest) (throughEntry464 seed) verify464

end Wits.Gaussian.V14.Geo.Bare
