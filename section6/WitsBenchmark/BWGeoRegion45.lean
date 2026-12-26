/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion42

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock45 : inspectAll (fun n => regionTest (45+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough48 (n : ℕ) (hn : n < 48) : regionTest n = true := by
  rcases lt_or_ge n 45 with h|h
  · exact regThrough45 n h
  have ht := inspect_spec (fun m => regionTest (45+m)) regBlock45 (by omega : n-45 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
