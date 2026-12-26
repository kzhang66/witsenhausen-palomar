/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCover10

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover20 : inspectAll (fun n => sectorRow (20+n)) 10 = true := by decide +kernel

theorem checkedCover30 (n : ℕ) (hn : n < 30) : sectorRow n = true := by
  rcases lt_or_ge n 20 with h|h
  · exact checkedCover20 n h
  have ht := inspect_spec (fun m => sectorRow (20+m)) okCover20 (by omega : n-20 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
