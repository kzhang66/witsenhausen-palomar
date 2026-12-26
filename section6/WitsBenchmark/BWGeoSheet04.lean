/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoSheet03

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem dataSheet4 : inspectAll (fun n => sheetOK (4000+n)) 1000 = true := BW.Geo.sheet_of (by decide +kernel)

theorem sheetThrough5 (n : ℕ) (hn : n < 5000) : sheetOK n = true := by
  rcases lt_or_ge n 4000 with h|h
  · exact sheetThrough4 n h
  have ht := inspect_spec (fun m => sheetOK (4000+m)) dataSheet4 (by omega : n-4000 < 1000)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
