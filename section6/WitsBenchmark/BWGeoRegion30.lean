/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion27

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock30 : inspectAll (fun n => regionTest (30+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough33 (n : ℕ) (hn : n < 33) : regionTest n = true := by
  rcases lt_or_ge n 30 with h|h
  · exact regThrough30 n h
  have ht := inspect_spec (fun m => regionTest (30+m)) regBlock30 (by omega : n-30 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
