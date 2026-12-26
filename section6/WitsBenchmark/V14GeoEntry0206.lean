/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0197

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries206 : inspectAll (fun n => entryTest (206+n)) 9 = true := by decide +kernel

theorem throughEntry215 (n : ℕ) (hn : n < 215) : entryTest n = true := by
  rcases lt_or_ge n 206 with h|h
  · exact throughEntry206 n h
  have ht := inspect_spec (fun m => entryTest (206+m)) checkEntries206 (by omega : n-206 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
