/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0971_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify980 : inspectAll (fun n => entryTest (980+n)) 3 = true := Fast.entries_of (g := fun n => 980+n) (by decide +kernel)

theorem throughEntry983 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 983, entryTest i = true := add_checks (p:=entryTest) (throughEntry980 seed) verify980

theorem verify983 : inspectAll (fun n => entryTest (983+n)) 3 = true := Fast.entries_of (g := fun n => 983+n) (by decide +kernel)

theorem throughEntry986 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 986, entryTest i = true := add_checks (p:=entryTest) (throughEntry983 seed) verify983

theorem verify986 : inspectAll (fun n => entryTest (986+n)) 3 = true := Fast.entries_of (g := fun n => 986+n) (by decide +kernel)

theorem throughEntry989 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 989, entryTest i = true := add_checks (p:=entryTest) (throughEntry986 seed) verify986

end Wits.Gaussian.V14.Geo.Bare
