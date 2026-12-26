/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion30

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock33 : inspectAll (fun n => regionTest (33+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough36 (n : ℕ) (hn : n < 36) : regionTest n = true := by
  rcases lt_or_ge n 33 with h|h
  · exact regThrough33 n h
  have ht := inspect_spec (fun m => regionTest (33+m)) regBlock33 (by omega : n-33 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
