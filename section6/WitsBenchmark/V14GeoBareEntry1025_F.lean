/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BEnt
public import WitsBenchmark.V14GeoBareEntry1016_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem verify1025 : inspectAll (fun n => entryTest (1025+n)) 3 = true := Fast.entries_of (g := fun n => 1025+n) (by decide +kernel)

theorem throughEntry1028 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1028, entryTest i = true := add_checks (p:=entryTest) (throughEntry1025 seed) verify1025

theorem verify1028 : inspectAll (fun n => entryTest (1028+n)) 3 = true := Fast.entries_of (g := fun n => 1028+n) (by decide +kernel)

theorem throughEntry1031 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1031, entryTest i = true := add_checks (p:=entryTest) (throughEntry1028 seed) verify1028

theorem verify1031 : inspectAll (fun n => entryTest (1031+n)) 3 = true := Fast.entries_of (g := fun n => 1031+n) (by decide +kernel)

theorem throughEntry1034 (seed : ∀ i < 431, entryTest i = true) :
    ∀ i < 1034, entryTest i = true := add_checks (p:=entryTest) (throughEntry1031 seed) verify1031

end Wits.Gaussian.V14.Geo.Bare
