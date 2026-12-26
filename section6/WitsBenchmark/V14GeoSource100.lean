/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource075

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk100 : inspectAll (fun n => tailTest (100+n)) 25 = true := by decide +kernel

theorem qThrough125 (n : ℕ) (hn : n < 125) : tailTest n = true := by
  rcases lt_or_ge n 100 with h|h
  · exact qThrough100 n h
  have ht := inspect_spec (fun m => tailTest (100+m)) qChunk100 (by omega : n-100 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
