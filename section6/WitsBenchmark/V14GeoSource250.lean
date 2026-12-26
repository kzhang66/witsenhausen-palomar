/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource225

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk250 : inspectAll (fun n => tailTest (250+n)) 25 = true := by decide +kernel

theorem qThrough275 (n : ℕ) (hn : n < 275) : tailTest n = true := by
  rcases lt_or_ge n 250 with h|h
  · exact qThrough250 n h
  have ht := inspect_spec (fun m => tailTest (250+m)) qChunk250 (by omega : n-250 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
