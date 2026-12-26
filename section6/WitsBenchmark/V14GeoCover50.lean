/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCover40

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover50 : inspectAll (fun n => sectorRow (50+n)) 10 = true := by decide +kernel

theorem checkedCover60 (n : ℕ) (hn : n < 60) : sectorRow n = true := by
  rcases lt_or_ge n 50 with h|h
  · exact checkedCover50 n h
  have ht := inspect_spec (fun m => sectorRow (50+m)) okCover50 (by omega : n-50 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
