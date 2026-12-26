/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion75

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock78 : inspectAll (fun n => regionTest (78+n)) 1 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough79 (n : ℕ) (hn : n < 79) : regionTest n = true := by
  rcases lt_or_ge n 78 with h|h
  · exact regThrough78 n h
  have ht := inspect_spec (fun m => regionTest (78+m)) regBlock78 (by omega : n-78 < 1)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
