/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0872_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify881 : inspectAll (fun n => entryTest (881+n)) 3 = true := Fast.entries_of (g := fun n => 881+n) (by decide +kernel)

theorem throughEntry884 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 884, entryTest i = true := add_checks (p:=entryTest) (throughEntry881 seed) verify881

theorem verify884 : inspectAll (fun n => entryTest (884+n)) 3 = true := Fast.entries_of (g := fun n => 884+n) (by decide +kernel)

theorem throughEntry887 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 887, entryTest i = true := add_checks (p:=entryTest) (throughEntry884 seed) verify884

theorem verify887 : inspectAll (fun n => entryTest (887+n)) 3 = true := Fast.entries_of (g := fun n => 887+n) (by decide +kernel)

theorem throughEntry890 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 890, entryTest i = true := add_checks (p:=entryTest) (throughEntry887 seed) verify887

end Wits.Gaussian.V14.Geo.Bare
