/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource200

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk225 : inspectAll (fun n => tailTest (225+n)) 25 = true := by decide +kernel

theorem qThrough250 (n : ℕ) (hn : n < 250) : tailTest n = true := by
  rcases lt_or_ge n 225 with h|h
  · exact qThrough225 n h
  have ht := inspect_spec (fun m => tailTest (225+m)) qChunk225 (by omega : n-225 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
