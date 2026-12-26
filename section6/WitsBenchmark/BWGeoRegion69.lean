/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoRegion66

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem regBlock69 : inspectAll (fun n => regionTest (69+n)) 3 = true := BW.Geo.region_of (by decide +kernel)

theorem regThrough72 (n : ℕ) (hn : n < 72) : regionTest n = true := by
  rcases lt_or_ge n 69 with h|h
  · exact regThrough69 n h
  have ht := inspect_spec (fun m => regionTest (69+m)) regBlock69 (by omega : n-69 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
