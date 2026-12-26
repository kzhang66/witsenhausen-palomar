/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion36

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock39 : inspectAll (fun n => regionTest (39+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough42 (n : ℕ) (hn : n < 42) : regionTest n = true := by
  rcases lt_or_ge n 39 with h|h
  · exact regThrough39 n h
  have ht := inspect_spec (fun m => regionTest (39+m)) regBlock39 (by omega : n-39 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
