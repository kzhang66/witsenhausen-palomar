/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCover00

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover10 : inspectAll (fun n => sectorRow (10+n)) 10 = true := by decide +kernel

theorem checkedCover20 (n : ℕ) (hn : n < 20) : sectorRow n = true := by
  rcases lt_or_ge n 10 with h|h
  · exact checkedCover10 n h
  have ht := inspect_spec (fun m => sectorRow (10+m)) okCover10 (by omega : n-10 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
