/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion48

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock51 : inspectAll (fun n => regionTest (51+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough54 (n : ℕ) (hn : n < 54) : regionTest n = true := by
  rcases lt_or_ge n 51 with h|h
  · exact regThrough51 n h
  have ht := inspect_spec (fun m => regionTest (51+m)) regBlock51 (by omega : n-51 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
