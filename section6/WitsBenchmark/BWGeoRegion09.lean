/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion06

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock9 : inspectAll (fun n => regionTest (9+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough12 (n : ℕ) (hn : n < 12) : regionTest n = true := by
  rcases lt_or_ge n 9 with h|h
  · exact regThrough9 n h
  have ht := inspect_spec (fun m => regionTest (9+m)) regBlock9 (by omega : n-9 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
