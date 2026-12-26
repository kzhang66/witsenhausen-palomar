/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion72

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock75 : inspectAll (fun n => regionTest (75+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough78 (n : ℕ) (hn : n < 78) : regionTest n = true := by
  rcases lt_or_ge n 75 with h|h
  · exact regThrough75 n h
  have ht := inspect_spec (fun m => regionTest (75+m)) regBlock75 (by omega : n-75 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
