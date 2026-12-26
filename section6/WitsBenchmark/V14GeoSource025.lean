/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWGeoBand42
public import WitsBenchmark.V14GeoArrow_M

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk25 : inspectAll (fun n => tailTest (25+n)) 25 = true := by decide +kernel

theorem qThrough50 (n : ℕ) (hn : n < 50) : tailTest n = true := by
  rcases lt_or_ge n 25 with h|h
  · exact inspect_spec tailTest tail_first h
  have ht := inspect_spec (fun m => tailTest (25+m)) qChunk25 (by omega : n-25 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
