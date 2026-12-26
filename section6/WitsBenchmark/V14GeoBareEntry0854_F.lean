/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0845_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify854 : inspectAll (fun n => entryTest (854+n)) 3 = true := Fast.entries_of (g := fun n => 854+n) (by decide +kernel)

theorem throughEntry857 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 857, entryTest i = true := add_checks (p:=entryTest) (throughEntry854 seed) verify854

theorem verify857 : inspectAll (fun n => entryTest (857+n)) 3 = true := Fast.entries_of (g := fun n => 857+n) (by decide +kernel)

theorem throughEntry860 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 860, entryTest i = true := add_checks (p:=entryTest) (throughEntry857 seed) verify857

theorem verify860 : inspectAll (fun n => entryTest (860+n)) 3 = true := Fast.entries_of (g := fun n => 860+n) (by decide +kernel)

theorem throughEntry863 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 863, entryTest i = true := add_checks (p:=entryTest) (throughEntry860 seed) verify860

end Wits.Gaussian.V14.Geo.Bare
