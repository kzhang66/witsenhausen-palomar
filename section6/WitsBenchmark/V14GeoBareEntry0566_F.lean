/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0557_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify566 : inspectAll (fun n => entryTest (566+n)) 3 = true := Fast.entries_of (g := fun n => 566+n) (by decide +kernel)

theorem throughEntry569 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 569, entryTest i = true := add_checks (p:=entryTest) (throughEntry566 seed) verify566

theorem verify569 : inspectAll (fun n => entryTest (569+n)) 3 = true := Fast.entries_of (g := fun n => 569+n) (by decide +kernel)

theorem throughEntry572 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 572, entryTest i = true := add_checks (p:=entryTest) (throughEntry569 seed) verify569

theorem verify572 : inspectAll (fun n => entryTest (572+n)) 3 = true := Fast.entries_of (g := fun n => 572+n) (by decide +kernel)

theorem throughEntry575 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 575, entryTest i = true := add_checks (p:=entryTest) (throughEntry572 seed) verify572

end Wits.Gaussian.V14.Geo.Bare
