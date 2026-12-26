/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0953_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify962 : inspectAll (fun n => entryTest (962+n)) 3 = true := Fast.entries_of (g := fun n => 962+n) (by decide +kernel)

theorem throughEntry965 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 965, entryTest i = true := add_checks (p:=entryTest) (throughEntry962 seed) verify962

theorem verify965 : inspectAll (fun n => entryTest (965+n)) 3 = true := Fast.entries_of (g := fun n => 965+n) (by decide +kernel)

theorem throughEntry968 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 968, entryTest i = true := add_checks (p:=entryTest) (throughEntry965 seed) verify965

theorem verify968 : inspectAll (fun n => entryTest (968+n)) 3 = true := Fast.entries_of (g := fun n => 968+n) (by decide +kernel)

theorem throughEntry971 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 971, entryTest i = true := add_checks (p:=entryTest) (throughEntry968 seed) verify968

end Wits.Gaussian.V14.Geo.Bare
