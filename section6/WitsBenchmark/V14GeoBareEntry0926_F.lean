/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0917_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify926 : inspectAll (fun n => entryTest (926+n)) 3 = true := Fast.entries_of (g := fun n => 926+n) (by decide +kernel)

theorem throughEntry929 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 929, entryTest i = true := add_checks (p:=entryTest) (throughEntry926 seed) verify926

theorem verify929 : inspectAll (fun n => entryTest (929+n)) 3 = true := Fast.entries_of (g := fun n => 929+n) (by decide +kernel)

theorem throughEntry932 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 932, entryTest i = true := add_checks (p:=entryTest) (throughEntry929 seed) verify929

theorem verify932 : inspectAll (fun n => entryTest (932+n)) 3 = true := Fast.entries_of (g := fun n => 932+n) (by decide +kernel)

theorem throughEntry935 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 935, entryTest i = true := add_checks (p:=entryTest) (throughEntry932 seed) verify932

end Wits.Gaussian.V14.Geo.Bare
