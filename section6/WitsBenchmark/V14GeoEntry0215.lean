/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0206

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries215 : inspectAll (fun n => entryTest (215+n)) 9 = true := by decide +kernel

theorem throughEntry224 (n : ℕ) (hn : n < 224) : entryTest n = true := by
  rcases lt_or_ge n 215 with h|h
  · exact throughEntry215 n h
  have ht := inspect_spec (fun m => entryTest (215+m)) checkEntries215 (by omega : n-215 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
