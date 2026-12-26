/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeo
public import WitsBenchmark.V14GeoSource600
public import WitsBenchmark.V14GeoSheet

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem dataSheet0 : inspectAll (fun n => sheetOK (0+n)) 1000 = true := BW.Geo.sheet_of (by decide +kernel)

theorem sheetThrough1 (n : ℕ) (hn : n < 1000) : sheetOK n = true := by
  have h : 0 ≤ n := Nat.zero_le _
  have ht := inspect_spec (fun m => sheetOK (0+m)) dataSheet0 (by omega : n-0 < 1000)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
