/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoSheet06

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem dataSheet7 : inspectAll (fun n => sheetOK (7000+n)) 1000 = true := BW.Geo.sheet_of (by decide +kernel)

theorem sheetThrough8 (n : ℕ) (hn : n < 8000) : sheetOK n = true := by
  rcases lt_or_ge n 7000 with h|h
  · exact sheetThrough7 n h
  have ht := inspect_spec (fun m => sheetOK (7000+m)) dataSheet7 (by omega : n-7000 < 1000)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
