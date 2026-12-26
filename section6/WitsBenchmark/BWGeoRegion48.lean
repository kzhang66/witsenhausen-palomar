/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion45

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock48 : inspectAll (fun n => regionTest (48+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough51 (n : ℕ) (hn : n < 51) : regionTest n = true := by
  rcases lt_or_ge n 48 with h|h
  · exact regThrough48 n h
  have ht := inspect_spec (fun m => regionTest (48+m)) regBlock48 (by omega : n-48 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
