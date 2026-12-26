/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion54

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock57 : inspectAll (fun n => regionTest (57+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough60 (n : ℕ) (hn : n < 60) : regionTest n = true := by
  rcases lt_or_ge n 57 with h|h
  · exact regThrough57 n h
  have ht := inspect_spec (fun m => regionTest (57+m)) regBlock57 (by omega : n-57 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
