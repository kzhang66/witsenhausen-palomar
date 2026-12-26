/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0980_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify989 : inspectAll (fun n => entryTest (989+n)) 3 = true := Fast.entries_of (g := fun n => 989+n) (by decide +kernel)

theorem throughEntry992 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 992, entryTest i = true := add_checks (p:=entryTest) (throughEntry989 seed) verify989

theorem verify992 : inspectAll (fun n => entryTest (992+n)) 3 = true := Fast.entries_of (g := fun n => 992+n) (by decide +kernel)

theorem throughEntry995 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 995, entryTest i = true := add_checks (p:=entryTest) (throughEntry992 seed) verify992

theorem verify995 : inspectAll (fun n => entryTest (995+n)) 3 = true := Fast.entries_of (g := fun n => 995+n) (by decide +kernel)

theorem throughEntry998 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 998, entryTest i = true := add_checks (p:=entryTest) (throughEntry995 seed) verify995

end Wits.Gaussian.V14.Geo.Bare
