/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCoverCode
public import WitsBenchmark.BWGeoObsBlock73

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover0 : inspectAll (fun n => sectorRow (0+n)) 10 = true := by decide +kernel

theorem checkedCover10 (n : ℕ) (hn : n < 10) : sectorRow n = true := by
  have h : 0 ≤ n := Nat.zero_le _
  have ht := inspect_spec (fun m => sectorRow (0+m)) okCover0 (by omega : n-0 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
