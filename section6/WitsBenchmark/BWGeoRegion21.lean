/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion18

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock21 : inspectAll (fun n => regionTest (21+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough24 (n : ℕ) (hn : n < 24) : regionTest n = true := by
  rcases lt_or_ge n 21 with h|h
  · exact regThrough21 n h
  have ht := inspect_spec (fun m => regionTest (21+m)) regBlock21 (by omega : n-21 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
