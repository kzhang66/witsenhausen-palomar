/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0755_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify764 : inspectAll (fun n => entryTest (764+n)) 3 = true := Fast.entries_of (g := fun n => 764+n) (by decide +kernel)

theorem throughEntry767 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 767, entryTest i = true := add_checks (p:=entryTest) (throughEntry764 seed) verify764

theorem verify767 : inspectAll (fun n => entryTest (767+n)) 3 = true := Fast.entries_of (g := fun n => 767+n) (by decide +kernel)

theorem throughEntry770 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 770, entryTest i = true := add_checks (p:=entryTest) (throughEntry767 seed) verify767

theorem verify770 : inspectAll (fun n => entryTest (770+n)) 3 = true := Fast.entries_of (g := fun n => 770+n) (by decide +kernel)

theorem throughEntry773 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 773, entryTest i = true := add_checks (p:=entryTest) (throughEntry770 seed) verify770

end Wits.Gaussian.V14.Geo.Bare
