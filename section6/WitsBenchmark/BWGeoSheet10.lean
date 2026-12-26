/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoSheet09

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem dataSheet10 : inspectAll (fun n => sheetOK (10000+n)) 1000 = true := BW.Geo.sheet_of (by decide +kernel)

theorem sheetThrough11 (n : ℕ) (hn : n < 11000) : sheetOK n = true := by
  rcases lt_or_ge n 10000 with h|h
  · exact sheetThrough10 n h
  have ht := inspect_spec (fun m => sheetOK (10000+m)) dataSheet10 (by omega : n-10000 < 1000)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
