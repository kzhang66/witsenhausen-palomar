/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoReg
public import WitsBenchmark.V14GeoRegionRegistry

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock0 : inspectAll (fun n => regionTest (0+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough3 (n : ℕ) (hn : n < 3) : regionTest n = true := by
  have h : 0 ≤ n := Nat.zero_le _
  have ht := inspect_spec (fun m => regionTest (0+m)) regBlock0 (by omega : n-0 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
