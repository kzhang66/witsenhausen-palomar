/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource150

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk175 : inspectAll (fun n => tailTest (175+n)) 25 = true := by decide +kernel

theorem qThrough200 (n : ℕ) (hn : n < 200) : tailTest n = true := by
  rcases lt_or_ge n 175 with h|h
  · exact qThrough175 n h
  have ht := inspect_spec (fun m => tailTest (175+m)) qChunk175 (by omega : n-175 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
