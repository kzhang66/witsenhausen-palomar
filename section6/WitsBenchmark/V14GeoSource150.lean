/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource125

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk150 : inspectAll (fun n => tailTest (150+n)) 25 = true := by decide +kernel

theorem qThrough175 (n : ℕ) (hn : n < 175) : tailTest n = true := by
  rcases lt_or_ge n 150 with h|h
  · exact qThrough150 n h
  have ht := inspect_spec (fun m => tailTest (150+m)) qChunk150 (by omega : n-150 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
