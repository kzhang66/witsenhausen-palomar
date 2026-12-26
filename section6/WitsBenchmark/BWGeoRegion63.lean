/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion60

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock63 : inspectAll (fun n => regionTest (63+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough66 (n : ℕ) (hn : n < 66) : regionTest n = true := by
  rcases lt_or_ge n 63 with h|h
  · exact regThrough63 n h
  have ht := inspect_spec (fun m => regionTest (63+m)) regBlock63 (by omega : n-63 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
