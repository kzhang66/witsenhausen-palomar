/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCover30

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover40 : inspectAll (fun n => sectorRow (40+n)) 10 = true := by decide +kernel

theorem checkedCover50 (n : ℕ) (hn : n < 50) : sectorRow n = true := by
  rcases lt_or_ge n 40 with h|h
  · exact checkedCover40 n h
  have ht := inspect_spec (fun m => sectorRow (40+m)) okCover40 (by omega : n-40 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
