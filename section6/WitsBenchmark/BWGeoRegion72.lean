/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion69

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock72 : inspectAll (fun n => regionTest (72+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough75 (n : ℕ) (hn : n < 75) : regionTest n = true := by
  rcases lt_or_ge n 72 with h|h
  · exact regThrough72 n h
  have ht := inspect_spec (fun m => regionTest (72+m)) regBlock72 (by omega : n-72 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
