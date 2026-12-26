/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion00

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock3 : inspectAll (fun n => regionTest (3+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough6 (n : ℕ) (hn : n < 6) : regionTest n = true := by
  rcases lt_or_ge n 3 with h|h
  · exact regThrough3 n h
  have ht := inspect_spec (fun m => regionTest (3+m)) regBlock3 (by omega : n-3 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
