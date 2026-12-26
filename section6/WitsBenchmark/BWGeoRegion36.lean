/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion33

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock36 : inspectAll (fun n => regionTest (36+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough39 (n : ℕ) (hn : n < 39) : regionTest n = true := by
  rcases lt_or_ge n 36 with h|h
  · exact regThrough36 n h
  have ht := inspect_spec (fun m => regionTest (36+m)) regBlock36 (by omega : n-36 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
