/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion09

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock12 : inspectAll (fun n => regionTest (12+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough15 (n : ℕ) (hn : n < 15) : regionTest n = true := by
  rcases lt_or_ge n 12 with h|h
  · exact regThrough12 n h
  have ht := inspect_spec (fun m => regionTest (12+m)) regBlock12 (by omega : n-12 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
