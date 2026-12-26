/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCover50

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okCover60 : inspectAll (fun n => sectorRow (60+n)) 10 = true := by decide +kernel

theorem checkedCover70 (n : ℕ) (hn : n < 70) : sectorRow n = true := by
  rcases lt_or_ge n 60 with h|h
  · exact checkedCover60 n h
  have ht := inspect_spec (fun m => sectorRow (60+m)) okCover60 (by omega : n-60 < 10)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
