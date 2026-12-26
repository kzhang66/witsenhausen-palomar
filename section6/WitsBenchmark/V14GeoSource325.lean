/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource300

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk325 : inspectAll (fun n => tailTest (325+n)) 25 = true := by decide +kernel

theorem qThrough350 (n : ℕ) (hn : n < 350) : tailTest n = true := by
  rcases lt_or_ge n 325 with h|h
  · exact qThrough325 n h
  have ht := inspect_spec (fun m => tailTest (325+m)) qChunk325 (by omega : n-325 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
