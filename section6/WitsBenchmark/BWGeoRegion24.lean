/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion21

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock24 : inspectAll (fun n => regionTest (24+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough27 (n : ℕ) (hn : n < 27) : regionTest n = true := by
  rcases lt_or_ge n 24 with h|h
  · exact regThrough24 n h
  have ht := inspect_spec (fun m => regionTest (24+m)) regBlock24 (by omega : n-24 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
