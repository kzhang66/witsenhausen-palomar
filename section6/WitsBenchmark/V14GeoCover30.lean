/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCover20

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover30 : inspectAll (fun n => sectorRow (30+n)) 10 = true := by decide +kernel

theorem checkedCover40 (n : ℕ) (hn : n < 40) : sectorRow n = true := by
  rcases lt_or_ge n 30 with h|h
  · exact checkedCover30 n h
  have ht := inspect_spec (fun m => sectorRow (30+m)) okCover30 (by omega : n-30 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
