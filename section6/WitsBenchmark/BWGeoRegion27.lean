/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion24

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock27 : inspectAll (fun n => regionTest (27+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough30 (n : ℕ) (hn : n < 30) : regionTest n = true := by
  rcases lt_or_ge n 27 with h|h
  · exact regThrough27 n h
  have ht := inspect_spec (fun m => regionTest (27+m)) regBlock27 (by omega : n-27 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
