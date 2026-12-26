/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion39

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock42 : inspectAll (fun n => regionTest (42+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough45 (n : ℕ) (hn : n < 45) : regionTest n = true := by
  rcases lt_or_ge n 42 with h|h
  · exact regThrough42 n h
  have ht := inspect_spec (fun m => regionTest (42+m)) regBlock42 (by omega : n-42 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
