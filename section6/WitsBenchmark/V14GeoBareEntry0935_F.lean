/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0926_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify935 : inspectAll (fun n => entryTest (935+n)) 3 = true := Fast.entries_of (g := fun n => 935+n) (by decide +kernel)

theorem throughEntry938 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 938, entryTest i = true := add_checks (p:=entryTest) (throughEntry935 seed) verify935

theorem verify938 : inspectAll (fun n => entryTest (938+n)) 3 = true := Fast.entries_of (g := fun n => 938+n) (by decide +kernel)

theorem throughEntry941 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 941, entryTest i = true := add_checks (p:=entryTest) (throughEntry938 seed) verify938

theorem verify941 : inspectAll (fun n => entryTest (941+n)) 3 = true := Fast.entries_of (g := fun n => 941+n) (by decide +kernel)

theorem throughEntry944 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 944, entryTest i = true := add_checks (p:=entryTest) (throughEntry941 seed) verify941

end Wits.Gaussian.V14.Geo.Bare
