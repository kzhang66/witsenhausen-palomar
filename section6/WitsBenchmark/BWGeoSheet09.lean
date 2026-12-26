/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoSheet08

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem dataSheet9 : inspectAll (fun n => sheetOK (9000+n)) 1000 = true := BW.Geo.sheet_of (by decide +kernel)

theorem sheetThrough10 (n : ℕ) (hn : n < 10000) : sheetOK n = true := by
  rcases lt_or_ge n 9000 with h|h
  · exact sheetThrough9 n h
  have ht := inspect_spec (fun m => sheetOK (9000+m)) dataSheet9 (by omega : n-9000 < 1000)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
