/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCover60

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover70 : inspectAll (fun n => sectorRow (70+n)) 4 = true := by decide +kernel

theorem checkedCover74 (n : ℕ) (hn : n < 74) : sectorRow n = true := by
  rcases lt_or_ge n 70 with h|h
  · exact checkedCover70 n h
  have ht := inspect_spec (fun m => sectorRow (70+m)) okCover70 (by omega : n-70 < 4)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
