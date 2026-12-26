/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry0881_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify890 : inspectAll (fun n => entryTest (890+n)) 3 = true := Fast.entries_of (g := fun n => 890+n) (by decide +kernel)

theorem throughEntry893 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 893, entryTest i = true := add_checks (p:=entryTest) (throughEntry890 seed) verify890

theorem verify893 : inspectAll (fun n => entryTest (893+n)) 3 = true := Fast.entries_of (g := fun n => 893+n) (by decide +kernel)

theorem throughEntry896 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 896, entryTest i = true := add_checks (p:=entryTest) (throughEntry893 seed) verify893

theorem verify896 : inspectAll (fun n => entryTest (896+n)) 3 = true := Fast.entries_of (g := fun n => 896+n) (by decide +kernel)

theorem throughEntry899 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 899, entryTest i = true := add_checks (p:=entryTest) (throughEntry896 seed) verify896

end Wits.Gaussian.V14.Geo.Bare
