/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoSheet02

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem dataSheet3 : inspectAll (fun n => sheetOK (3000+n)) 1000 = true := BW.Geo.sheet_of (by decide +kernel)

theorem sheetThrough4 (n : ℕ) (hn : n < 4000) : sheetOK n = true := by
  rcases lt_or_ge n 3000 with h|h
  · exact sheetThrough3 n h
  have ht := inspect_spec (fun m => sheetOK (3000+m)) dataSheet3 (by omega : n-3000 < 1000)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
