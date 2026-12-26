/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSource575

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem qChunk600 : inspectAll (fun n => tailTest (600+n)) 25 = true := by decide +kernel

theorem qThrough625 (n : ℕ) (hn : n < 625) : tailTest n = true := by
  rcases lt_or_ge n 600 with h|h
  · exact qThrough600 n h
  have ht := inspect_spec (fun m => tailTest (600+m)) qChunk600 (by omega : n-600 < 25)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
