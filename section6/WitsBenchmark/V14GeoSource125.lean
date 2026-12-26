/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource100

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk125 : inspectAll (fun n => tailTest (125+n)) 25 = true := by decide +kernel

theorem qThrough150 (n : ℕ) (hn : n < 150) : tailTest n = true := by
  rcases lt_or_ge n 125 with h|h
  · exact qThrough125 n h
  have ht := inspect_spec (fun m => tailTest (125+m)) qChunk125 (by omega : n-125 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
