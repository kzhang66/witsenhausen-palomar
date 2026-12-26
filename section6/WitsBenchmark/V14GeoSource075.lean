/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource050

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk75 : inspectAll (fun n => tailTest (75+n)) 25 = true := by decide +kernel

theorem qThrough100 (n : ℕ) (hn : n < 100) : tailTest n = true := by
  rcases lt_or_ge n 75 with h|h
  · exact qThrough75 n h
  have ht := inspect_spec (fun m => tailTest (75+m)) qChunk75 (by omega : n-75 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
