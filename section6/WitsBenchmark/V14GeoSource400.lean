/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource375

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk400 : inspectAll (fun n => tailTest (400+n)) 25 = true := by decide +kernel

theorem qThrough425 (n : ℕ) (hn : n < 425) : tailTest n = true := by
  rcases lt_or_ge n 400 with h|h
  · exact qThrough400 n h
  have ht := inspect_spec (fun m => tailTest (400+m)) qChunk400 (by omega : n-400 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
