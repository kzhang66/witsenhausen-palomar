/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0521_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify530 : inspectAll (fun n => entryTest (530+n)) 3 = true := Fast.entries_of (g := fun n => 530+n) (by decide +kernel)

theorem throughEntry533 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 533, entryTest i = true := add_checks (p:=entryTest) (throughEntry530 seed) verify530

theorem verify533 : inspectAll (fun n => entryTest (533+n)) 3 = true := Fast.entries_of (g := fun n => 533+n) (by decide +kernel)

theorem throughEntry536 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 536, entryTest i = true := add_checks (p:=entryTest) (throughEntry533 seed) verify533

theorem verify536 : inspectAll (fun n => entryTest (536+n)) 3 = true := Fast.entries_of (g := fun n => 536+n) (by decide +kernel)

theorem throughEntry539 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 539, entryTest i = true := add_checks (p:=entryTest) (throughEntry536 seed) verify536

end Wits.Gaussian.V14.Geo.Bare
