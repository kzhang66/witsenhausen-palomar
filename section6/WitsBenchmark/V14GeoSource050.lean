/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource025

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk50 : inspectAll (fun n => tailTest (50+n)) 25 = true := by decide +kernel

theorem qThrough75 (n : ℕ) (hn : n < 75) : tailTest n = true := by
  rcases lt_or_ge n 50 with h|h
  · exact qThrough50 n h
  have ht := inspect_spec (fun m => tailTest (50+m)) qChunk50 (by omega : n-50 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
