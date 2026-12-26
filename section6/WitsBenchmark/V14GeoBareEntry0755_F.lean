/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0746_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify755 : inspectAll (fun n => entryTest (755+n)) 3 = true := Fast.entries_of (g := fun n => 755+n) (by decide +kernel)

theorem throughEntry758 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 758, entryTest i = true := add_checks (p:=entryTest) (throughEntry755 seed) verify755

theorem verify758 : inspectAll (fun n => entryTest (758+n)) 3 = true := Fast.entries_of (g := fun n => 758+n) (by decide +kernel)

theorem throughEntry761 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 761, entryTest i = true := add_checks (p:=entryTest) (throughEntry758 seed) verify758

theorem verify761 : inspectAll (fun n => entryTest (761+n)) 3 = true := Fast.entries_of (g := fun n => 761+n) (by decide +kernel)

theorem throughEntry764 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 764, entryTest i = true := add_checks (p:=entryTest) (throughEntry761 seed) verify761

end Wits.Gaussian.V14.Geo.Bare
