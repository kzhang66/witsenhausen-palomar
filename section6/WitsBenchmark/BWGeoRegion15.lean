/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion12

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock15 : inspectAll (fun n => regionTest (15+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough18 (n : ℕ) (hn : n < 18) : regionTest n = true := by
  rcases lt_or_ge n 15 with h|h
  · exact regThrough15 n h
  have ht := inspect_spec (fun m => regionTest (15+m)) regBlock15 (by omega : n-15 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
