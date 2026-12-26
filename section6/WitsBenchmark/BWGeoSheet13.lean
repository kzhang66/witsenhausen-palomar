/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoSheet12

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem dataSheet13 : inspectAll (fun n => sheetOK (13000+n)) 1000 = true := BW.Geo.sheet_of (by decide +kernel)

theorem sheetThrough14 (n : ℕ) (hn : n < 14000) : sheetOK n = true := by
  rcases lt_or_ge n 13000 with h|h
  · exact sheetThrough13 n h
  have ht := inspect_spec (fun m => sheetOK (13000+m)) dataSheet13 (by omega : n-13000 < 1000)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
