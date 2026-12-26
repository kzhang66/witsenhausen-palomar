/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource175

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk200 : inspectAll (fun n => tailTest (200+n)) 25 = true := by decide +kernel

theorem qThrough225 (n : ℕ) (hn : n < 225) : tailTest n = true := by
  rcases lt_or_ge n 200 with h|h
  · exact qThrough200 n h
  have ht := inspect_spec (fun m => tailTest (200+m)) qChunk200 (by omega : n-200 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
