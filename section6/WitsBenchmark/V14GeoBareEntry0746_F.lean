/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0737_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify746 : inspectAll (fun n => entryTest (746+n)) 3 = true := Fast.entries_of (g := fun n => 746+n) (by decide +kernel)

theorem throughEntry749 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 749, entryTest i = true := add_checks (p:=entryTest) (throughEntry746 seed) verify746

theorem verify749 : inspectAll (fun n => entryTest (749+n)) 3 = true := Fast.entries_of (g := fun n => 749+n) (by decide +kernel)

theorem throughEntry752 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 752, entryTest i = true := add_checks (p:=entryTest) (throughEntry749 seed) verify749

theorem verify752 : inspectAll (fun n => entryTest (752+n)) 3 = true := Fast.entries_of (g := fun n => 752+n) (by decide +kernel)

theorem throughEntry755 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 755, entryTest i = true := add_checks (p:=entryTest) (throughEntry752 seed) verify752

end Wits.Gaussian.V14.Geo.Bare
