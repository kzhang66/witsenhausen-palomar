/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource350

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk375 : inspectAll (fun n => tailTest (375+n)) 25 = true := by decide +kernel

theorem qThrough400 (n : ℕ) (hn : n < 400) : tailTest n = true := by
  rcases lt_or_ge n 375 with h|h
  · exact qThrough375 n h
  have ht := inspect_spec (fun m => tailTest (375+m)) qChunk375 (by omega : n-375 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
