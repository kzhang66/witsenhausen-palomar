/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource550

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk575 : inspectAll (fun n => tailTest (575+n)) 25 = true := by decide +kernel

theorem qThrough600 (n : ℕ) (hn : n < 600) : tailTest n = true := by
  rcases lt_or_ge n 575 with h|h
  · exact qThrough575 n h
  have ht := inspect_spec (fun m => tailTest (575+m)) qChunk575 (by omega : n-575 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
