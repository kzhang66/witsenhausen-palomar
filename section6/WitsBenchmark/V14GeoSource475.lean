/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource450

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk475 : inspectAll (fun n => tailTest (475+n)) 25 = true := by decide +kernel

theorem qThrough500 (n : ℕ) (hn : n < 500) : tailTest n = true := by
  rcases lt_or_ge n 475 with h|h
  · exact qThrough475 n h
  have ht := inspect_spec (fun m => tailTest (475+m)) qChunk475 (by omega : n-475 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
