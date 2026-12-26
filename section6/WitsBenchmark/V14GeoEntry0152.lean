/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0143

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries152 : inspectAll (fun n => entryTest (152+n)) 9 = true := by decide +kernel

theorem throughEntry161 (n : ℕ) (hn : n < 161) : entryTest n = true := by
  rcases lt_or_ge n 152 with h|h
  · exact throughEntry152 n h
  have ht := inspect_spec (fun m => entryTest (152+m)) checkEntries152 (by omega : n-152 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
