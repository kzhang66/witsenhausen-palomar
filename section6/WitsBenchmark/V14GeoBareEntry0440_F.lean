/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0431_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify440 : inspectAll (fun n => entryTest (440+n)) 3 = true := Fast.entries_of (g := fun n => 440+n) (by decide +kernel)

theorem throughEntry443 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 443, entryTest i = true := add_checks (p:=entryTest) (throughEntry440 seed) verify440

theorem verify443 : inspectAll (fun n => entryTest (443+n)) 3 = true := Fast.entries_of (g := fun n => 443+n) (by decide +kernel)

theorem throughEntry446 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 446, entryTest i = true := add_checks (p:=entryTest) (throughEntry443 seed) verify443

theorem verify446 : inspectAll (fun n => entryTest (446+n)) 3 = true := Fast.entries_of (g := fun n => 446+n) (by decide +kernel)

theorem throughEntry449 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 449, entryTest i = true := add_checks (p:=entryTest) (throughEntry446 seed) verify446

end Wits.Gaussian.V14.Geo.Bare
