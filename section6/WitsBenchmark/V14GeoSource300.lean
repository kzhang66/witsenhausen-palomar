/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource275

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk300 : inspectAll (fun n => tailTest (300+n)) 25 = true := by decide +kernel

theorem qThrough325 (n : ℕ) (hn : n < 325) : tailTest n = true := by
  rcases lt_or_ge n 300 with h|h
  · exact qThrough300 n h
  have ht := inspect_spec (fun m => tailTest (300+m)) qChunk300 (by omega : n-300 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
