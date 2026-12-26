/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoSheet01

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem dataSheet2 : inspectAll (fun n => sheetOK (2000+n)) 1000 = true := BW.Geo.sheet_of (by decide +kernel)

theorem sheetThrough3 (n : ℕ) (hn : n < 3000) : sheetOK n = true := by
  rcases lt_or_ge n 2000 with h|h
  · exact sheetThrough2 n h
  have ht := inspect_spec (fun m => sheetOK (2000+m)) dataSheet2 (by omega : n-2000 < 1000)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
