/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0944_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify953 : inspectAll (fun n => entryTest (953+n)) 3 = true := Fast.entries_of (g := fun n => 953+n) (by decide +kernel)

theorem throughEntry956 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 956, entryTest i = true := add_checks (p:=entryTest) (throughEntry953 seed) verify953

theorem verify956 : inspectAll (fun n => entryTest (956+n)) 3 = true := Fast.entries_of (g := fun n => 956+n) (by decide +kernel)

theorem throughEntry959 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 959, entryTest i = true := add_checks (p:=entryTest) (throughEntry956 seed) verify956

theorem verify959 : inspectAll (fun n => entryTest (959+n)) 3 = true := Fast.entries_of (g := fun n => 959+n) (by decide +kernel)

theorem throughEntry962 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 962, entryTest i = true := add_checks (p:=entryTest) (throughEntry959 seed) verify959

end Wits.Gaussian.V14.Geo.Bare
