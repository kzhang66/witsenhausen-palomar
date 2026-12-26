/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0611_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify620 : inspectAll (fun n => entryTest (620+n)) 3 = true := Fast.entries_of (g := fun n => 620+n) (by decide +kernel)

theorem throughEntry623 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 623, entryTest i = true := add_checks (p:=entryTest) (throughEntry620 seed) verify620

theorem verify623 : inspectAll (fun n => entryTest (623+n)) 3 = true := Fast.entries_of (g := fun n => 623+n) (by decide +kernel)

theorem throughEntry626 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 626, entryTest i = true := add_checks (p:=entryTest) (throughEntry623 seed) verify623

theorem verify626 : inspectAll (fun n => entryTest (626+n)) 3 = true := Fast.entries_of (g := fun n => 626+n) (by decide +kernel)

theorem throughEntry629 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 629, entryTest i = true := add_checks (p:=entryTest) (throughEntry626 seed) verify626

end Wits.Gaussian.V14.Geo.Bare
