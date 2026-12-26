/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource500

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk525 : inspectAll (fun n => tailTest (525+n)) 25 = true := by decide +kernel

theorem qThrough550 (n : ℕ) (hn : n < 550) : tailTest n = true := by
  rcases lt_or_ge n 525 with h|h
  · exact qThrough525 n h
  have ht := inspect_spec (fun m => tailTest (525+m)) qChunk525 (by omega : n-525 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
