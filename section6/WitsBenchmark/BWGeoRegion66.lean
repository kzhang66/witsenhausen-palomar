/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion63

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock66 : inspectAll (fun n => regionTest (66+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough69 (n : ℕ) (hn : n < 69) : regionTest n = true := by
  rcases lt_or_ge n 66 with h|h
  · exact regThrough66 n h
  have ht := inspect_spec (fun m => regionTest (66+m)) regBlock66 (by omega : n-66 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
